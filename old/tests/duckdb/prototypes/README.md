# SF2 operator and function experiments

Run `tests/duckdb/prototypes/run.sh /path/to/sf2` with the existing DuckDB 2.0.1 SDK in
`.lake/build/duckdb-test/sdk` or set `DUCKDB_SDK`. The directory must contain
`tpch-sf2.db` and the matching `iceberg/{orders,lineitem,part,customer}` tables.
Use the original TPC-H SF2 fixture only.

The driver uses explicit SQL inputs for each experiment. DuckDB prepares the control and
input physical plans. For operator experiments the driver attaches a fixed single-threaded
sink/source to the input. Functions are registered only in the benchmark process.
No SummonDB plan selection or lowering changes are involved.

One thread, one warmup, then two runs in opposite orders on arm64. The timer covers the
physical executor and result collection. Preparation and comparison are outside the timer.
Each pair returned identical BIGINT row multisets, including duplicate counts. Comparison
ignores ordering. Only Q13-full rows measure a full query with its original output.
These paired controls differ from the plans in the published 22-query benchmark.

## Integrated four-thread benchmark

The [SF2](../../../benchmark-results/tpch-sf2.md) and [SF10](../../../benchmark-results/tpch-sf10.md) reports cover all 22 queries on each storage
format. Lean selects ordered matching for Q13 and Q16 and parallel dense decimal
SUM for Q18. The execution callback verifies that DuckDB's execution wrapper
references the exact physical root and starts timing after wrapper preparation.
Both planners include result collection and use the same layout for each query.

The integrated SUM accepts one bounded BIGINT key and one DECIMAL(15,2)
column. It preserves NULL keys and all-NULL groups, accumulates at full width
and leaves HAVING downstream. Workers share a single table with page locks.
The SF2 measurements predate spill support. For SF10, the dense SUM uses
DuckDB buffer blocks containing 16,000 sums and two bitmaps each. Workers pin
the current block and release it when moving on. DuckDB can evict previously
used blocks to temporary storage. The 60-million-key domain needs up to 3,751
blocks, about 938 MiB with the default block size. The operator checks the
block allocation and partition directory against the smaller of 1 GiB and
DuckDB's operator budget. If it does not fit, the regular aggregate is used.
The cap applies to this table, not the entire query or other concurrent work.

### Reproducing the layouts and measurements

The [row-group experiment](../../../benchmark-results/iceberg-row-groups.md)
shows how to add a smaller-group Snappy copy to the automatic catalog and
compares SF2 and SF10 results.

Set `ROOT` to a fixture with `tpch-sf10.db` and the base `iceberg/` export.
Both output directories must be new. Use `SF=2` for a corresponding SF2
fixture. Use the compiled benchmark executable as `BENCH` and have
`rsvg-convert` on PATH.

```sh
SF=10
python3 -B tests/duckdb/prototypes/layout.py "$DUCKDB_DIR/duckdb" "$ROOT" "$ROOT/sorted" --scale "$SF"
python3 -B tests/duckdb/prototypes/layout.py "$DUCKDB_DIR/duckdb" "$ROOT" "$ROOT/yearly" --scale "$SF" --year
python3 -B tests/duckdb/prototypes/layout_catalog.py "$DUCKDB_DIR/duckdb" "$ROOT"
tests/duckdb/prototypes/measure.sh "$BENCH" "$ROOT" "$SF"
```

The runner verifies the snapshot IDs, runs both planners with four threads
and two measured runs after one warmup, then generates the report and charts.
Each of the 22 groups contains four timings on one common linear scale.

### Automatic access path selection

The optional layout catalog contains complete reordered copies. It does not
contain pre-joined or aggregated rows. The generator reads the active snapshot,
orders all columns together, records source and target identity, and extracts
compressed bytes and bounds from the referenced Parquet files. The original
date and year copies share the source fixture and have independent column and
constraint verification. Keep this trusted local catalog with its immutable
fixture. Rebuild after changing the source. Counts and statistics alone cannot
establish equivalence for arbitrary external copies.

Set `SUMMON_ICEBERG_PERSPECTIVES=$ROOT/layouts.tsv` and supply the original
`SUMMON_ICEBERG_EVIDENCE=$ROOT/iceberg/catalog_evidence.json` to enable this path.
The measurement script does so when the file exists. Lean prices only retained
column chunks in row groups that could satisfy pushed scan filters. Unknown
bounds retain groups. It requires at least 20% estimated savings and actual
opportunity for group skipping. The estimates select a scan, never delete rows.
The adapter validates identities, schema and version hints before using the
chosen copy. It keeps scan filters, projection and runtime filters intact.

Different scans may choose different copies. The paired benchmark mirrors
the warmup choice on DuckDB's connection and refuses to report mismatched
copies if two occurrences of the same table need different layouts. Without
the catalog, the original two-layout schedule is available for reproducing
the earlier measurements. A file written in sorted order does not promise
globally ordered parallel output. This path does not elide SQL sorts.

The one-thread DuckDB layout measurements used to choose the earlier schedule are in
[date.csv](date.csv) and [year.csv](year.csv). Pass the copy directory as the
second argument to `run.sh` to reproduce either comparison. Q18 and Q21 benefited
from retaining order-key locality. Date sorting helped narrow ship-date windows.
[pruning.sql](pruning.sql) reads Parquet footers from the fixture root.
[Candidate groups](pruning.csv) indicate possible matches. Actual I/O may differ.
This glob-based diagnostic is specific to these single-snapshot fixtures and
cannot determine live Iceberg rows.

## Original single-thread experiment timings in milliseconds

These samples predate the parameterized matcher and bounded SUM changes.

Each cell shows control → trial and the change in mean time. [Raw samples](sf2.csv)
include both measurements and the number of result rows.

| Experiment | Native | Iceberg |
|---|---:|---:|
| Q4-small | 45.5 → 61.2 (+34.4%) | 88.1 → 107.1 (+21.6%) |
| Q4-bitmap | 44.6 → 52.3 (+17.4%) | 87.6 → 97.2 (+10.9%) |
| Q6-product | 25.1 → 25.6 (+2.2%) | 91.0 → 94.4 (+3.7%) |
| Q6-fused | 25.2 → 25.2 (-0.0%) | 91.4 → 96.1 (+5.2%) |
| Q13-ordered | 234.0 → 207.9 (-11.2%) | 268.9 → 241.1 (-10.4%) |
| Q13-prefilter | 238.3 → 244.9 (+2.8%) | 272.4 → 273.1 (+0.2%) |
| Q13-full-like | 271.3 → 236.0 (-13.0%) | 413.8 → 313.8 (-24.2%) |
| Q13-full-case | 319.0 → 236.9 (-25.7%) | 399.8 → 313.9 (-21.5%) |
| Q14-join | 38.5 → 30.8 (-20.2%) | 154.4 → 134.3 (-13.0%) |
| Q15-ties | 31.2 → 26.2 (-16.1%) | 95.0 → 84.5 (-11.1%) |
| Q17-threshold | 28.4 → 27.3 (-4.1%) | 139.5 → 134.1 (-3.8%) |
| Q18-dense | 213.2 → 62.5 (-70.7%) | 260.0 → 88.2 (-66.1%) |
| Q18-runs | 212.4 → 94.2 (-55.6%) | 255.1 → 120.5 (-52.8%) |
| Q21-existence | 413.7 → 135.9 (-67.2%) | 478.5 → 182.6 (-61.8%) |

## Interpretation and limits

- **Q13** compares a binary, case-sensitive ordered search for `%special%requests%`
  with SQL LIKE. The scalar search starts the second literal after the first ends.
  The full-query version checks 16 candidate positions at a time on arm64 and verifies
  exact bytes for every possible match. The other full control uses the existing
  `CASE` prefilter on `requests`. The count-only prefilter experiment uses `special`.
  Generalization would require literal parameters and matching collation and escape rules.
- **Q18** emits order keys and quantities in hundredths after HAVING. The dense
  array costs about 92 MiB per execution. The runs variant first combines adjacent
  keys and still handles noncontiguous repeats. It loses to the simpler dense version.
  Neither includes subsequent joins, ordering or Top-N.
- **Q21** tracks whether an order has multiple suppliers and exactly one distinct
  late supplier, preserving its late row count. The array costs about 137 MiB.
  The grouped SQL control is expensive. The existing selective full plan can already
  run faster than this fragment on native storage. A full-query comparison is essential.
- **Q14** builds a unique part classification and accumulates both revenue totals,
  before division. **Q15** returns every supplier tied for maximum revenue, before
  fetching attributes. Both use integer ten-thousandths.
- **Q17** retains selected detail rows, compares integer quantity against a rational
  threshold, and returns cents before annualization. Its control uses a filtered
  window average. Floating-point boundary behavior may differ on other data.
- **Q4** encodes the five priorities by their unique leading digits. Both the
  lineitem bitmap and the orders byte array lost. Q4 and Q14 use ordered UNION ALL
  inputs and reject build rows after probing begins.
- **Q6** compares checked scalar multiplication and fused multiplication plus SUM
  with DECIMAL arithmetic, returning ten-thousandths. Neither shows a convincing win.

The kernels assume non-null SF2 columns, positive prices, populated aggregates,
bounded keys, and SF2 arithmetic ranges that fit signed 64-bit accumulators.
These are benchmark assumptions. Production use would require verified bounds,
NULL and empty-input behavior, memory budgeting, and safe parallel execution.

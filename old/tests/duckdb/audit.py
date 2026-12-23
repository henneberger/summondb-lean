"""Check the separately compiled candidate, excluding fixture setup and the SQL oracle."""
from pathlib import Path
import sys

core = Path(__file__).resolve().parents[2] / "SummonDB"
for source in [core.parent / "lakefile.toml", core.with_suffix(".lean"), *core.rglob("*.lean")]:
    if "duckdb" in source.read_text().lower():
        raise SystemExit(f"backend reference outside test adapter in {source}")

symbols = Path(sys.argv[1]).read_text()
for name in ("Optimizer::", "OptimizerExtension::", "PhysicalPlanGenerator::", "Planner::Optimize",
             "Connection::Query", "Connection::Prepare", "Connection::SendQuery",
             "Connection::ExtractPlan", "ClientContext::Query", "ClientContext::Prepare",
             "ClientContext::PendingQuery", "Connection::PendingQuery"):
    if "duckdb::" + name in symbols:
        raise SystemExit(f"unexpected candidate dependency {name}")
for name in ("Connection::ExtractStatements", "PlannerExtension::Register(", "Planner::CreatePlan(", "PreparedStatement::PreparedStatement(",
             "PreparedStatement::Execute(", "PhysicalTableScan::PhysicalTableScan(",
             "PhysicalHashJoin::PhysicalHashJoin("):
    if "duckdb::" + name not in symbols:
        raise SystemExit(f"missing candidate dependency {name}")
print("Candidate dependency check passed")

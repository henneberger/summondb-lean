import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Map;
import java.util.UUID;
import org.apache.iceberg.*;
import org.apache.iceberg.hadoop.HadoopFileIO;
import org.apache.iceberg.io.*;
import org.apache.iceberg.parquet.ParquetUtil;

// Single-commit fixture. Apache Iceberg writes v3 manifests and assigns row IDs.
public final class PublishV3 implements TableOperations {
    private final Path dir;
    private final FileIO io = new HadoopFileIO(new org.apache.hadoop.conf.Configuration());
    private TableMetadata state;
    private final String hint = UUID.randomUUID().toString();
    PublishV3(Path dir, Schema schema) {
        this.dir = dir;
        state = TableMetadata.newTableMetadata(schema, PartitionSpec.unpartitioned(),
            dir.toUri().toString(), Map.of("format-version","3","write.parquet.compression-codec",
                System.getProperty("fixture.codec", "uncompressed")));
    }
    public FileIO io() { return io; }
    public TableMetadata current() { return state; }
    public TableMetadata refresh() { return state; }
    public LocationProvider locationProvider() {
        return LocationProviders.locationsFor(dir.toUri().toString(), state.properties());
    }
    public String metadataFileLocation(String name) {
        return dir.resolve("metadata").resolve(name).toUri().toString();
    }
    public void commit(TableMetadata old, TableMetadata next) {
        if (old != state || next.formatVersion()!=3) throw new IllegalStateException();
        TableMetadataParser.write(next,io.newOutputFile(metadataFileLocation(hint+".metadata.json")));
        state = TableMetadataParser.read(io,metadataFileLocation(hint+".metadata.json"));
    }
    public static void main(String[] args) throws Exception {
        for (String path : args) {
            Path dir = Path.of(path).toAbsolutePath();
            Schema schema = SchemaParser.fromJson(Files.readString(dir.resolve("schema.json")));
            PublishV3 ops = new PublishV3(dir,schema);
            Table table = new BaseTable(ops,dir.toString());
            AppendFiles append = table.newFastAppend();
            long n = 0;
            try (var files = Files.list(dir.resolve("data"))) {
                for (Path p : files.sorted().filter(f -> f.toString().endsWith(".parquet")).toList()) {
                    InputFile f = ops.io.newInputFile(p.toUri().toString());
                    Metrics m = ParquetUtil.fileMetrics(f,MetricsConfig.forTable(table));
                    append.appendFile(DataFiles.builder(table.spec()).withInputFile(f)
                        .withFormat(FileFormat.PARQUET).withMetrics(m).build());
                    n += m.recordCount();
                }
            }
            append.commit();
            Snapshot snap = ops.state.currentSnapshot();
            long cursor = 0;
            for (ManifestFile manifest : snap.dataManifests(ops.io)) {
                if (manifest.firstRowId()!=cursor) throw new IllegalStateException("manifest lineage");
                cursor += manifest.addedRowsCount();
            }
            if (n==0 || cursor!=n || snap.firstRowId()!=0 || snap.addedRows()!=n || ops.state.nextRowId()!=n)
                throw new IllegalStateException("snapshot lineage");
            Files.writeString(dir.resolve("metadata/version-hint.text"),ops.hint);
            System.out.println(dir+" v3 rows="+n);
        }
    }
}

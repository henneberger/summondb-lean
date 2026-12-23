#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/../.."
input=${1:?pass the directory containing the SF10 iceberg-q*.input files}
lake build icebergStreamProbe
.lake/build/bin/icebergStreamProbe "$@"

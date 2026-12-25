#!/bin/sh
# Unpack the certificates for n >= 11 (about 770 MB). Needed for `lake build A404022` and `lake build A404023`.
set -e
cd "$(dirname "$0")/../certs"
for f in */*.gz; do
  [ -f "${f%.gz}" ] || { gzip -dc "$f" > "${f%.gz}.tmp" && mv "${f%.gz}.tmp" "${f%.gz}"; }
done

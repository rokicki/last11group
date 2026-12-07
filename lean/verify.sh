#!/bin/bash
# Build the checker and run the complete proof (about 2 minutes, 8 GB of memory).
# Needs Lean 4 (elan); `lake` is looked up on PATH, then in ~/.elan/bin.
set -e
cd "$(dirname "$0")"
LAKE=$(command -v lake || echo "$HOME/.elan/bin/lake")
"$LAKE" build
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
for f in certG gbar_R22 R22_gives_z171; do bzip2 -dc data/$f.cert.bz2 > "$T/$f.cert"; done
.lake/build/bin/fullcheck data/table.txt "$T/certG.cert" "$T/gbar_R22.cert" "$T/R22_gives_z171.cert" data/comb.txt

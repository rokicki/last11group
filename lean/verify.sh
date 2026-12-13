#!/bin/bash
# Build the checker and run the complete proof, including the order of the
# group (about 2.5 minutes, 6 GB of memory).
# Needs Lean 4 (elan); `lake` is looked up on PATH, then in ~/.elan/bin.
set -e
cd "$(dirname "$0")"
LAKE=$(command -v lake || echo "$HOME/.elan/bin/lake")
"$LAKE" build
P=../hard/proof
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
bzip2 -dc $P/schreier.cert.bz2 > "$T/schreier.cert"
bzip2 -dc $P/R22_from_z171.txt.bz2 > "$T/R22_from_z171.txt"
bzip2 -dc $P/order.cert.bz2 > "$T/order.cert"
.lake/build/bin/ordercheck $P/table.txt "$T/schreier.cert" "$T/R22_from_z171.txt" $P/R22_gives_z171.txt $P/words.txt $P/order_exps.txt "$T/order.cert"

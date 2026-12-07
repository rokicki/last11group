#!/bin/bash
# mkcert.sh name maxrules goalword relator...
# Build first:  g++ -O3 -march=native -std=c++17 -pthread -o kbx_chain kbx.cpp
#               g++ -O2 -std=c++17 -o provtrim provtrim.cpp
#               g++ -O2 -std=c++17 -pthread -o chainer chainer.cpp
# and the Lean checker (../../lean: lake build).
# Two kbx passes (provenance, then elementary steps for the needed rules),
# chain construction, and the Lean-verified check.  Output: certs/name.cert
set -e
name=$1; maxr=$2; goal=$3; shift 3
D=certs; mkdir -p $D
echo "goal $goal" > $D/$name.goals
./kbx_chain -batch 16 -threads 8 -maxrules $maxr -prov $D/$name.prov -goals $D/$name.goals "$@" > $D/$name.log1 2>&1 || true
./provtrim $D/$name.prov -goal goal -out $D/$name.cone > $D/$name.trim
./kbx_chain -batch 16 -threads 8 -maxrules $maxr -cone $D/$name.cone -chain $D/$name.chain -goals $D/$name.goals "$@" > $D/$name.log2 2>&1 || true
./chainer $D/$name.chain $D/$name.cert -goal goal $goal -threads 8 -tmax 60 -maxrules 20000 "$@" | head -5
rm -f $D/$name.prov
../../lean/.lake/build/bin/kbcheck $D/$name.cert | cut -c1-300

#!/bin/bash
# Build hard/proof/order.cert from order_goals.txt (see order_exps.g,
# order_goals.py).  Needs kbx_chain, provtrim, chainer built from ../../hard/kbx
# (see ../../hard/kbx/mkcert.sh) in directory $K.  Takes about a minute.
set -e
K=${K:-../../hard/kbx}
R="aaa abaBBBAB aBaBaBBAbbaBabABaBABAB"
$K/kbx_chain -batch 16 -threads 8 -maxrules 20000000 -prov o.prov -goals order_goals.txt $R > log1 2>&1 || true
$K/provtrim o.prov -out o.cone > o.trim
$K/kbx_chain -batch 16 -threads 8 -maxrules 20000000 -cone o.cone -chain o.chain -goals order_goals.txt $R > log2 2>&1 || true
$K/chainer o.chain order.cert -goals order_goals.txt -threads 8 -tmax 60 -maxrules 20000 $R

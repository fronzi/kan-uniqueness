#!/usr/bin/env python3
"""Runs only section A3 (Lemma MIX, cases (i)-(iii)) of verify_explin_crosscheck.py.

The computation is the function sectionA3_MIX of that script, unchanged; this driver only calls it and
prints the summary of its checks.  The full script takes about 300 s; this section takes a few seconds.
Run:  cd exploration && python3 verify_explin_crosscheck_A3.py > verify_explin_crosscheck_A3.log 2>&1
"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_explin_crosscheck as V

t0 = time.time()
V.sectionA3_MIX()
npass = sum(1 for r in V.RESULTS if r[1])
print(f"\nSUMMARY (section A3 only): {npass}/{len(V.RESULTS)} PASS, {len(V.RESULTS) - npass} FAIL; {time.time() - t0:.1f}s")

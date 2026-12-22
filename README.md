# Code and data for "Uniqueness of shallow Kolmogorov–Arnold networks: sparse nodes, few inputs, and exact reconstruction"

Author of the paper: Marco Fronzi.

This folder contains the scripts, logs and Lean files cited in the paper. The paths below are the
paths the paper cites (Section S4 of the Supplementary Material, "Code and data", and the sections that cite a script by path).
Section, theorem and appendix numbers refer to the paper; numbers with the prefix S refer to its Supplementary Material.

Licence: MIT (see `LICENSE`).

## Software

| Item | Version |
|---|---|
| Python | 3.10.13 |
| SymPy | 1.14.0 |
| mpmath | 1.3.0 |
| NumPy | 1.26.4 (only `make_figures.py`) |
| Matplotlib | 3.8.0 (only `make_figures.py`) |
| Lean / Mathlib | `v4.37.0-rc1` (see `formal/lean_theorem_m/README.md`) |

All checks in `exploration/` are exact (SymPy, rationals, Groebner bases over Q), except where a script
labels a value as a floating-point or high-precision numerical check. `make_figures.py` works in double
precision.

## How to run

From this folder:

```sh
python3 exploration/<script>.py > <output file>
```

Each script prints its results to standard output; compare the output with the `.log` file of the same name.
Apart from timings, dates and the command line printed in some headers, the output should be the same.
Some logs start with a header line that records the command, the versions and the date, and end with the
run time and exit status; these lines were added by the shell when the log was made. Seeds, where used, are
fixed in the scripts.

`exploration/make_figures.py` writes PDF and PNG files to `exploration/figures_check/`.

For the Lean files, see `formal/lean_theorem_m/README.md`.

## Files

### Main text

| File | What it checks | Where in the paper | Run time |
|---|---|---|---|
| `exploration/verify_uniqueness_examples.py` (+ `.log`) | Exact checks of the examples: Examples 4.3 and 4.4, Propositions 5.4, 5.5 (W1) and 5.8 (W2) (identities, hypotheses, non-membership in the gauge orbit), Example 6.7; some items use 30- or 40-digit evaluation, as the script states | Sections 4 and 5, Example 6.7 | 2 s |
| `exploration/verify_exact_reconstruction.py` (+ `.log`) | The exact-data construction (ratio variant) on the laws I1, III2, III3, I3, II1; output compared with the known network up to the gauge group; one 30-digit numerical residual, labelled as a numerical check | Section 7 | 2 s |
| `exploration/reconstruction_common.py` | Shared routines of `verify_exact_reconstruction.py` (module, no log) | Section 7 | – |
| `exploration/reconstruction_laws.py` | Test laws of `verify_exact_reconstruction.py` (module, no log) | Section 7 | – |
| `exploration/verify_closed_forms.py` (+ `.log`) | The closed forms (5′), (6′) and the forced diagonal, as exact identities for a generic two-node network with symbolic data | Section 7 (closed forms of Section 6) | 1 s |
| `exploration/make_figures.py` (+ `.log`) | Makes Figures 1 (`fig3_hessian_blocks`) and 2 (`fig6_reconstruction`); prints the numbers shown | Figures 1 and 2 | 2 s |
| `exploration/verify_width_range.py` (+ `.log`) | Identity (1) of Appendix C for any number of distinct nodes; for m ≤ n ≤ 2m−2, the network of the sharpness construction and a competitor with n−m+1 ≤ m−1 nodes; (A2), (A4_m) | Section 9 | 2 s |

### Appendices

| File | What it checks | Where in the paper | Run time |
|---|---|---|---|
| `exploration/verify_sharpness_family.py` (+ `.log`) | Identity (1) and the claims of the proof of Proposition 2.3, for m = 2, 3, 4 | Appendix C | 17 s |
| `exploration/verify_hessian_steps.py` (+ `.log`) | Algebraic steps of the Hessian proof of Theorem 5.2 (items CB and ST are the ones cited) | Supplementary Section S1 (Lemmas S1.3, S1.6) | 3 s |
| `exploration/verify_hessian_n3_witness.py` (+ `.log`) | The n = 3 witness of Remark S1.9, for symbolic e_1, e_2, e_3 | Supplementary Section S1, Remark S1.9 | 3 s |
| `exploration/verify_hessian_n3_all_s.py` (+ `.log`) | Remark S1.9: the claims on Q_s for every s = 1, 2, 3 | Supplementary Section S1, Remark S1.9 | 1 s |
| `exploration/verify_hessian_remark_n3.py` (+ `.log`) | The identity of Remark S1.9 alone | Supplementary Section S1, Remark S1.9 | 1 s |
| `exploration/verify_webs_bol_bound.py` (+ `.log`) | Illustration of the bound of Lemma S2.5 on two linear planar webs (not used in the proof) | Supplementary Section S2, Lemma S2.5 | 24 s |
| `exploration/verify_webs_lemmas.py` (+ `.log`) | Computational steps of the web appendix, and the planar minors of the example of Proposition 5.4 | Supplementary Section S2, Remark S2.8 | 1 s |
| `exploration/verify_webs_examples.py` (+ `.log`) | The examples discussed in Remark S2.8 | Supplementary Section S2, Remark S2.8 | 1 s |
| `exploration/verify_explin_cpoly_exp2_exp2.py` (+ `.log`) | Lemma S3.22, exp2 + exp2 with all r_s ≠ 0 (Groebner bases) | Supplementary Section S3, Lemma S3.22, Section S3.10 | 19 s |
| `exploration/verify_explin_cpoly_exp2_degenerate.py` (+ `.log`) | Lemma S3.22, exp2 + exp2 with r_s = 0 on at least one input | Supplementary Section S3, Lemma S3.22 | 7 s |
| `exploration/verify_explin_cpoly_exp2_cubic.py` (+ `.log`) | Lemma S3.22, exp2 + cubic | Supplementary Section S3, Lemma S3.22 | 1 s |
| `exploration/verify_explin_der.py` (+ `.log`) | Lemma S3.12 on the listed instances | Supplementary Section S3, Lemma S3.12 | 7 s |
| `exploration/verify_explin_tensor_steps.py` (+ `.log`) | Lemmas S3.19 (generic values), S3.23 and S3.25 (type ⟨1,t,t²⟩) | Supplementary Section S3 | 3 s |
| `exploration/verify_explin_crosscheck.py` | Separately written exact checks of the appendix on exponential plus linear outer functions; the paper cites its section A3 | Supplementary Section S3, Lemma S3.19 | about 300 s (full run; no log of the full run is included) |
| `exploration/verify_explin_crosscheck_A3.py` (+ `.log`) | Runs only section A3 of `verify_explin_crosscheck.py` (Lemma S3.19, cases (i)–(iii), all nonzero values) | Supplementary Section S3, Lemma S3.19 | 7 s |

Run times were measured on a laptop and are only indicative.

### Lean

| Path | Content |
|---|---|
| `formal/lean_theorem_m/` | Lean 4 / Mathlib proof of Theorem 2.2 (`theoremM`), with the library files it imports and the pinned Lake project. See its `README.md` for the statement, the versions, the build commands and the axioms. That the Lean statement matches Theorem 2.2 was checked by reading, not by machine. |

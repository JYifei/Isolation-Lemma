# Isolation Lemma in Isabelle/HOL

My final year project at NTU (Aug 2025 – May 2026, supervised by Tan Yong Kiam).

The Isolation Lemma says that if you give each element of a finite ground set an
independent random weight, then with good probability a family of subsets has a
*unique* minimum-weight member. It is the step that makes the Mulmuley–Vazirani–Vazirani
parallel algorithm for perfect matching work.

This repository contains a machine-checked proof of the lemma and of its use in the
perfect matching algorithm. Most textbook proofs are short and leave the probability
space implicit; writing it down in Isabelle meant spelling out the product space,
the independence of each coordinate, and what "minimizer" means when ties are possible.

## Theories

| File | Contents |
|---|---|
| `Isolation_Lemma_Core.thy` | Weight functions, minimizers, and the combinatorial facts about ties |
| `Discrete_Collision_Bound.thy` | Bound on the probability that two independent discrete variables coincide |
| `Isolation_Lemma_General.thy` | The lemma for independent weights with arbitrary countable marginals |
| `Isolation_Lemma_Main.thy` | The standard statement: with weights uniform on `{1..N}`, the minimizer is unique with probability at least `1 - card(U)/N` |
| `Perfect_Matching_Parallel.thy` | Correctness of the parallel perfect matching algorithm, using the lemma for the uniqueness step |

About 1,900 lines in total.

## Building

Developed with Isabelle2025-1. Requires the AFP entry `Schwartz_Zippel`.

```
isabelle build -d . -v Isolation_Lemma
```

## Report

The LaTeX source of the FYP report is in `FYP Report/`; the compiled version is
`FYP Report/main.pdf`.

<p align="center"><img src="assets/banner.png" alt="Alien Hodge Motives IV"></p>

# Alien Hodge Motives IV: Spectral Transfer and the Hodge Standard Conjecture in Positive Characteristic

<p align="center"><b>The standard conjectures for cubic fourfolds, Fano complete intersections, and almost all reductions of rationally connected fourfolds.</b></p>

<p align="center">
<a href="https://doi.org/"><img src="https://img.shields.io/badge/DOI--1E5A88?style=flat" alt="DOI"></a>
<a href="https://hexagonmath.org/2612.00362"><img src="https://img.shields.io/badge/Hexagon-2612.00362-1E5A88?style=flat" alt="Hexagon 2612.00362"></a>
<a href="LICENSE"><img src="https://img.shields.io/badge/paper-CC%20BY%204.0-0A131E?style=flat" alt="Paper: CC BY 4.0"></a>
<a href="LICENSE-APACHE"><img src="https://img.shields.io/badge/Lean%20code-Apache%202.0-0A131E?style=flat" alt="Lean code: Apache 2.0"></a>
<img src="https://img.shields.io/badge/Lean%204-65%20theorems%2C%203%20axioms-536372?style=flat" alt="Lean 4: 65 theorems, three standard axioms">
<img src="https://img.shields.io/badge/pages-177-536372?style=flat" alt="177 pages">
<img src="https://img.shields.io/badge/version-1.0.0-536372?style=flat" alt="Version 1.0.0">
<a href="https://orcid.org/0009-0000-8718-222X"><img src="https://img.shields.io/badge/ORCID-0009--0000--8718--222X-A6CE39?style=flat" alt="ORCID 0009-0000-8718-222X"></a>
<a href="https://github.com/gai-mua/alien-hodge-motives-iv/releases/tag/v1.0.0"><img src="https://img.shields.io/badge/release-v1.0.0-0A131E?style=flat" alt="Release v1.0.0"></a>
<a href="https://grothendiecklab.com/"><img src="https://img.shields.io/badge/GAI--MUA-research-1E5A88?style=flat" alt="GAI-MUA research"></a>
</p>

## What the paper proves

The paper proves Grothendieck's standard conjectures, including the Hodge-type conjecture, for every smooth cubic
fourfold over an algebraically closed field of positive characteristic, for every Fano complete intersection fourfold
whose variety of lines is smooth of the expected dimension, and for almost all reductions of every rationally
connected fourfold over a number field.

The method is a transfer of positivity along correspondences that lift to characteristic zero. On the generic fibre
the Hodge–Riemann relations make the operator comparing the intersection form of the variety with the divisor form of
an auxiliary variety semisimple with positive spectrum; its minimal polynomial survives specialisation, and a square
root of the operator, a polynomial in it, carries the Hodge index theorem of the auxiliary variety in characteristic
$p$ to the intersection form on algebraic classes. The algebraic classes need not lift, and the correspondence need
not be an isometry.

The same method gives the standard conjectures for Gushel–Mukai fourfolds, for cubic sixfolds and eightfolds with
smooth schemes of linear spaces, and for Fermat hypersurfaces of every even dimension at almost all supersingular
primes. It identifies the lattices of algebraic classes of supersingular cubic fourfolds in characteristic $p \ge 5$
as positive definite lattices of determinant $p^{2\sigma}$. It deduces that, for almost all reductions, the Hodge-type
conjecture in codimension two for fourfolds of Hodge level at most two follows from existence statements in
characteristic zero; derives the positivity of the Goren–Oort cycles on quaternionic Shimura varieties from the Hodge
index theorem on an auxiliary surface; and reduces the undecided sign of the rank-seven hypergeometric motives of the
first paper of this series to the algebraicity of one Tate class over $\mathbb{Q}$. It proves that formal operations
on a variety and its powers cannot produce the missing sign, and locates the remaining wall in Hodge level four
outside abelian type. The finite cores are verified in Lean 4. The standard conjectures for general varieties are not
proved.

## The results at a glance

| Result | Statement |
|---|---|
| Cubic fourfolds | All standard conjectures in every positive characteristic. |
| Fano complete intersections | All standard conjectures when the variety of lines is smooth of the expected dimension. |
| Reductions | Almost all reductions of every rationally connected fourfold over a number field. |
| Further cases | Gushel–Mukai fourfolds, cubic sixfolds and eightfolds, Fermat hypersurfaces at almost all supersingular primes. |
| Lattices | Supersingular cubic fourfolds in characteristic $p \ge 5$: positive definite lattices of determinant $p^{2\sigma}$. |
| Rank seven | The undecided sign reduces to the algebraicity of one Tate class over $\mathbb{Q}$. |
| Formal core | 65 theorems in 9 Lean files, three standard axioms only. |

## The architecture of the argument

The transfer is made of four steps. The Hodge–Riemann relations of an auxiliary variety make a comparison operator
semisimple with positive spectrum on the generic fibre. Its minimal polynomial survives specialisation, so the
operator stays semisimple in characteristic $p$. A square root of the operator, which is a polynomial in it, is
algebraic and defined over the same field. Applying it to the Hodge index theorem of the auxiliary variety gives
positivity of the intersection form on the algebraic classes of the original variety — without the classes lifting and
without the correspondence being an isometry.

The wall is located where the method stops: formal operations on a variety and its powers cannot manufacture the
missing sign, and outside abelian type the remaining obstruction sits in Hodge level four.

## What is in this repository

| Path | Contents |
|---|---|
| `paper/` | the paper as published (177 pages) |
| `lean/` | the Lean 4 companion: 65 theorems in 9 files, with `lakefile`, `run_verify.sh` |
| `computations/` | the exact computations of the paper and their outputs |
| `verification/` | the build, axiom and replay logs of the companion |
| `supplement/` | the anchor table: every Lean theorem the paper cites |
| `ledger/` | the metadata, references, statement hashes and the final lock of the frozen version |
| `README.md`, `CITATION.cff`, `LICENSE`, `LICENSE-APACHE`, `NOTICE`, `SHA256SUMS` | citation, licences, digests |

The LaTeX source is not part of this repository; it is deposited with Hexagon, which compiles the paper.

## The Lean companion

The companion formalises the finite cores of the transfer: the Weil criterion, the Weil barrier, the amplification law,
the Hodge ladder, divisorial and coniveau dissolution, positivity transfer, the spectral square root, and the Asai
tensor computation. Every theorem is checked with only the three standard axioms.

```sh
cd lean
lake exe cache get
lake build
bash run_verify.sh
```

`verification/` holds the frozen logs and `LEAN.md`, the per-file theorem count with the axiom closure of each
theorem.

## Computations and verification

`computations/` contains the scripts and outputs of every exact computation: the specialisations, the operator
polynomials and their square roots, the lattice determinants, the Asai tensors, and the rank-seven tables. The
outputs are frozen; the scripts recompute them.

## Reproducing the paper

Three independent checks support the claims: the Lean companion decides the finite cores; the computations
recompute every arithmetic table; the verification logs record a build in which the kernel accepts every theorem and
the axiom audit finds nothing outside `propext`, `Classical.choice` and `Quot.sound`. The final lock
`ledger/final-v1.0.0.sha256` covers 168 files of the frozen version.

## Relation to the other papers

This is the fourth of the Alien Hodge Motives papers. The first constructs the motive and proves the fixed-point
theorem; the second proves the Shimura-variety positivity and the fourfold; the third abstracts the theory to Motivic
Unification; this paper proves the standard conjectures for cubic fourfolds and Fano complete intersections in
positive characteristic, and reduces the rank-seven case of the first paper to one Tate class. Each paper is deposited
and released on its own.

## Citation

```bibtex
@misc{ahm4,
  author       = {Vincent Liu},
  title        = {Alien Hodge Motives IV: Spectral Transfer and the Hodge Standard Conjecture in Positive Characteristic},
  version      = {1.0.0},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {},
  url          = {https://doi.org/}
}
```

## Licence

The text of the paper is licensed under the Creative Commons Attribution 4.0 International licence (`LICENSE`). The
Lean code and the scripts are licensed under the Apache License, Version 2.0 (`LICENSE-APACHE`). Mathlib is
distributed under Apache 2.0 by its authors and is not included here.

## Authorship and the use of AI

WiseMotif.ai is an AI-native company, and the work reported here was carried out throughout with AI assistance,
including the GAI-MUA engine itself. The architecture, the ideas and the theory of the engine originate with the
author, who is responsible for the work. The work is protected by copyright.

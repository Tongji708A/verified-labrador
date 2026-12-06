# Verified LaBRADOR in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-labrador/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-labrador/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *LaBRADOR: Compact Proofs for R1CS from Module-SIS* by Ward Beullens and Gregor Seiler (CRYPTO 2023, [IACR ePrint 2022/1341](https://eprint.iacr.org/2022/1341)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the algebraic commitment, projection, inner-product aggregation, and recursive extraction core of **LaBRADOR** (kernel trust level 0):

- **Two-Tier Hierarchical Ajtai Commitments (`OuterInnerCommitment.lean`)**: Multi-chunk inner Ajtai commitment folding linearity, outer commitment homomorphism, and the exact disjunctive binding reduction producing either an outer or an inner Module-SIS kernel witness.
- **Johnson–Lindenstrauss Random Projections (`JLNormProjection.lean`)**: Linearity under witness folding, antipodal Rademacher cross-term cancellation (`ℓ_2^2` expectation preservation), and `ℓ_∞` row bounds for ternary `{-1, 0, 1}` projection matrices.
- **Symmetric Garbage Polynomial Aggregation (`DotProductAggregation.lean`)**: Bilinear folded dot-product expansion over `r` witnesses, upper-triangular compression of symmetric `G_{i,j} = ⟨z_i, z_j⟩` cross-terms, and constant-term linear constraint batching.
- **Radix-`b` Decomposition & Multi-Challenge Extraction (`RecursiveExtraction.lean`)**: Base-`b` limb reconstruction, 2-challenge witness extraction, 3-challenge quadratic garbage extraction, and CRT non-unit zero-divisor obstructions.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Two-tier inner/outer Ajtai commitments & disjunctive Module-SIS binding reduction | `innerCommit_add`, `innerCommit_sub`, `innerCommit_linear_comb`, `outerCommit_add`, `outerCommit_smul`, `outerCommit_sub`, `two_tier_binding_reduction`, `hierarchical_sis_norm_bound` | [`OuterInnerCommitment.lean`](VerifiedLabrador/OuterInnerCommitment.lean) |
| Johnson–Lindenstrauss linearity, antipodal norm identity, and ternary row bounds | `jlProject_add`, `jlProject_smul`, `antipodal_cross_cancel`, `rademacher_two_coord_iso`, `rademacher_three_coord_iso`, `jlProject_row_linf_bound`, `jl_projected_norm_sq_nonneg` | [`JLNormProjection.lean`](VerifiedLabrador/JLNormProjection.lean) |
| Bilinear folded dot-product identity, symmetric garbage compression, and claim batching | `dotProd_symm`, `dotProd_bilinear_fold`, `symmetric_garbage_upper_triangle_two`, `constant_term_batching_sound` | [`DotProductAggregation.lean`](VerifiedLabrador/DotProductAggregation.lean) |
| Radix-`b` limb decomposition & unit-explicit witness/garbage extractors | `base_b_two_limb_reconstruct`, `labrador_fold_difference`, `labrador_two_challenge_witness_extract`, `garbage_eval_difference`, `garbage_divided_difference`, `labrador_garbage_three_challenge_extract`, `crt_nonunit_challenge_obstruction` | [`RecursiveExtraction.lean`](VerifiedLabrador/RecursiveExtraction.lean) |

Total machine-checked declarations audited: **26** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization of LaBRADOR, two implicit pen-and-paper simplifications surfaced as formal verification obstacles and were resolved:

1. **Implicit Two-Tier Collision Split in Hierarchical Ajtai Commitments ([`OuterInnerCommitment.lean`](VerifiedLabrador/OuterInnerCommitment.lean))**:
   - **Open Problem During Verification**: Informal security arguments state concisely that "opening an outer commitment to two distinct witness vectors yields a short Module-SIS kernel vector," glossing over whether the collision occurs in the outer commitment over chunk digests `T` or inside a specific inner witness chunk `Z_i`.
   - **Our Solution**: We formulate and prove the explicit constructive disjunctive reduction (`two_tier_binding_reduction`) together with the norm bound (`hierarchical_sis_norm_bound`), showing that any distinct pair `(Z_1, T_1) ≠ (Z_2, T_2)` sharing an outer commitment constructively produces either a nonzero outer SIS kernel vector `T_1 - T_2` or an explicit chunk index `idx` with `Z_1 idx - Z_2 idx` in the inner SIS kernel.
2. **Non-Domain Cyclotomic Ring Obstruction in Garbage-Polynomial Extraction ([`RecursiveExtraction.lean`](VerifiedLabrador/RecursiveExtraction.lean))**:
   - **Open Problem During Verification**: Recovering folded witnesses and symmetric quadratic garbage terms `G_{i,j}` via Vandermonde division fails over split cyclotomic rings whenever a challenge difference vanishes in even one CRT slot (`crt_nonunit_challenge_obstruction`).
   - **Our Solution**: We prove division-free 2-challenge witness extraction (`labrador_two_challenge_witness_extract`) and 3-challenge quadratic garbage extraction (`labrador_garbage_three_challenge_extract`) over any `[CommRing R]` via explicit unit-difference witnesses.

## Scope

This repository mechanizes the hierarchical Ajtai commitment algebra, antipodal JL norm identities, bilinear inner-product garbage folding, and special-soundness extraction relations of LaBRADOR. Continuous/tail Johnson–Lindenstrauss concentration probabilities (e.g., Lemma 2.1 tail bounds), operator-norm bounds of cyclotomic challenge sets, and ROM Fiat–Shamir reductions remain analytical assumptions outside this formalization.

## Axiom Audit

[`VerifiedLabrador/Audit/Axioms.lean`](VerifiedLabrador/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedLabrador/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_labrador,
  author       = {Xu, Hao},
  title        = {{Verified LaBRADOR}: A {Lean~4} Formalization of Hierarchical {Ajtai} Commitments, {JL} Projections, and Recursive Extraction for {LaBRADOR}},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-labrador}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *LaBRADOR: Compact Proofs for R1CS from Module-SIS* by Ward Beullens and Gregor Seiler (CRYPTO 2023, [IACR ePrint 2022/1341](https://eprint.iacr.org/2022/1341)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.

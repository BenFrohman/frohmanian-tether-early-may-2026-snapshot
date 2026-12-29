# Frohmanian Symplectic Tether (May 2026 Snapshot) — Conditional Machine-Checked Lean 4 Reduction

[![Lean Kernel Certificate](https://github.com/BenFrohman/frohmanian-tether-early-may-2026-snapshot/actions/workflows/kernel-certificate.yml/badge.svg)](https://github.com/BenFrohman/frohmanian-tether-early-may-2026-snapshot/actions/workflows/kernel-certificate.yml)
[![Lean Header Check](https://github.com/BenFrohman/frohmanian-tether-early-may-2026-snapshot/actions/workflows/lean-header.yml/badge.svg)](https://github.com/BenFrohman/frohmanian-tether-early-may-2026-snapshot/actions/workflows/lean-header.yml)
[![Citation Check](https://github.com/BenFrohman/frohmanian-tether-early-may-2026-snapshot/actions/workflows/citation-check.yml/badge.svg)](https://github.com/BenFrohman/frohmanian-tether-early-may-2026-snapshot/actions/workflows/citation-check.yml)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

This repository contains a **conditional, machine-checked Lean 4 reduction** of the May 28, 2026 Frohmanian Symplectic Tether framework for the 3D incompressible Navier–Stokes equations on the unit 3-torus $\mathbb{T}^3 = [0,1)^3$. Global regularity for 3D Navier–Stokes is not proved here. The four analytic hypotheses listed below remain unproved in this formalization. All `sorry` and `sorryAx` axioms have been eliminated across every built module (verified by `Lean.collectAxioms` and `leanchecker` using only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`), and every unproved analytic step is stated as an explicit, named `Prop` hypothesis.

## Comparison with the original May 28 source

The historical tag `v2026.05.28-historical` is in [BenFrohman/ns-tether-conditional-regularity-lean](https://github.com/BenFrohman/ns-tether-conditional-regularity-lean/tree/v2026.05.28-historical), at commit `b54ec8fe893db8edb4799d2eb4c97c28f948837c`. It does not exist in this archive repository. Byte-for-byte copies of its Lean files are stored under `historical/v2026.05.28-historical/` with a `.txt` suffix. These historical copies contain `sorry` and are not built or certified.

- [Full comparison: historical tag versus main at `6b643c1`](verbatim-diff/main-6b643c1/declarations.md)
- [Full comparison: historical tag versus this branch](verbatim-diff/current/declarations.md)
- [Original Step 1–5 scaffold, quoted word for word](verbatim-diff/current/scaffold.md)
- [Restoration details](verbatim-diff/README.md)

The original unconditional `frohmanian_symplectic_tether_theorem` has **not** been restored as a proved theorem. Its exact text is preserved in `Modules/GlobalRegularity.lean`, but its final divergence expression does not typecheck, and its uniqueness clause is false under the current definitions. The separately named conditional theorem contains the later result.

## Results Checked in Lean 4

1. **Unit-torus measure & L² orthogonal projection (`ForMathlib/Projection.lean`, `NS_Equations.lean`):**
   - `NavierStokes3D.volume` is Lebesgue measure restricted to $[0,1)^3$ (`IsProbabilityMeasure`).
   - `projection_orthogonal_to_u`: $\Pi_u(u) = 0$ a.e.
   - `Pi_u_is_the_L2_orthogonal_projection_onto_complement_of_u`: $\langle \Pi_u v, u \rangle_{L^2} = 0$.
   - `projector_orthogonality_pointwise_false`: non-degenerate counterexample ($u = e_0$, $v = x_1 e_0$) proving pointwise orthogonality fails even when $\int \|u\|^2 = 1$.
2. **Canonical degeneracy & classical Euler reproduction (`SymplecticTether.lean`):**
   - `tether_degeneracy`: $\mathfrak{T}_F(\omega)(F, H) = 0$ for all $F, \omega$ (given `h_dH` and `h_u_int`).
   - `tethered_reproduces_classical_euler`: $\{F, H\}_{\mathrm{FT}} = \{F, H\}_{\mathrm{LP}}$.
3. **Five-step uniqueness up to nonzero scale (`SymplecticTether.lean`, `Uniqueness.lean`):**
   - `uniqueness_from_steps_1_to_5`: any nontrivial antisymmetric bracket $B$ satisfying `(C1)–(C3)` and `Step1Locality`–`Step5HigherOrder` satisfies $\exists c \neq 0, B = c \cdot \mathfrak{T}_F$. `Step5HigherOrder` is an additional assumption introduced by the later formalization, not Benjamin Frohman's original Step 5. It assumes that $B$ is a scalar multiple of `TetherKernel`; the theorem adds that this scalar is nonzero when $B$ is nontrivial.
   - `TetherKernel_satisfies_steps_1_to_5`: **non-vacuity witness** proving `TetherKernel` itself satisfies all five steps (including quadratic scaling `Step2Degree` via `Pi_u_smul_left` and unconditional negative feedback `Step4Coefficient`).
   - `uniqueness_up_to_scale_from_C1_C3_false` & `counterexample_violates_step5`: two nontrivial linearly independent forms $(B_1, B_2)$ satisfy `(C1)–(C3)` alone, and cannot both satisfy `Step5HigherOrder`.
4. **Riccati comparison ODE phase-plane global bound & continuation reduction (`TetheredLyapunov.lean`, `GlobalRegularity.lean`):**
   - `riccati_ode_phase_plane_bound`: **proved unconditionally via the Mean Value Theorem** (first-crossing contradiction): any $C^1$ solution of $y' = C y^2 - \kappa'' y^3$ on $[0,\infty)$ with $C > 0$, $\kappa'' > 0$, $y(0) = y_0 \ge 0$ satisfies $0 \le y(t) \le \max(y_0, C/\kappa'')$ for all $t \ge 0$.
   - `lemma_3_1_uniform_bound_from_components` & `global_regularity_from_components`: reduces global smooth divergence-free regularity to four explicit named analytic hypotheses.

## Explicit Remaining Hypotheses

`GlobalRegularity.frohmanian_symplectic_tether_conditional_theorem` (`Modules/GlobalRegularity.lean`) and `GlobalRegularity.frohmanian_tether_conditional_theorem` (`NS_Millennium_Proof/Modules/GlobalRegularity.lean`) take the following explicit `Prop` arguments:

| Hypothesis | Meaning | Why It Remains a Hypothesis |
|---|---|---|
| `h_dH` (`KineticEnergyDerivativeIsVelocity`) | $\delta H / \delta \omega = u$ | Fréchet functional derivative identity on $\mathbb{T}^3$ not formalized in Mathlib |
| `h_u_int` | $u \in L^2(\mathbb{T}^3)$ (`Integrable (‖u‖²)`) | Regularity/integrability of Biot–Savart velocity field |
| `LocalExistenceHypothesis` | $T^*(u_0, \nu) > 0$ | Classical Leray–Kato local smooth existence (absent from Mathlib) |
| `RiccatiODEExistenceHypothesis` | $\exists y$ solving $y' = C y^2 - \kappa'' y^3$ on $[0,\infty)$ | Classical Picard–Lindelöf + continuation for cubic ODE (absent from Mathlib) |
| `TetheredDifferentialInequalityAndComparison` | $M_\varepsilon(t) \le y(t)$ on $[0, T]$ for all $T < T^*$ | Assumed comparison estimate; not proved here. This hypothesis does not require the bounded field itself to solve the Navier–Stokes equations; the passage to a global solution is assumed in `BealeKatoMajdaContinuation` |
| `BealeKatoMajdaContinuation` | Uniform vorticity bound + $T^* > 0 \implies$ global smooth `NS_PDE` | Classical Beale–Kato–Majda (1984) blowup criterion + parabolic smoothing (absent from Mathlib) |

The `Kernel certificate` workflow runs the build, the coverage gate, the axiom check, and the kernel check; its badge covers all four.

## Draft correspondence with the paper

[Semantics.lean](Semantics.lean) contains a draft transcription of the paper's conditional main claim and proves it equivalent to the main Lean theorem. This transcription is pending author approval. See [TRUTH_GATE.md](TRUTH_GATE.md); run `bash scripts/verify-lock.sh` to check it.

## Building

Install elan (the toolchain is pinned in `lean-toolchain`), then run:

```bash
lake exe cache get
lake build
```

## Machine-Written CI Kernel Certificates

Every merge to `main` runs `.github/workflows/kernel-certificate.yml`, which builds the entire Lean 4 project (`leanprover/lean4:v4.30.0-rc1`), enforces 100% module coverage, runs `sorry_scan.py`, verifies zero non-standard axioms via `Lean.collectAxioms`, and checks every module with `leanchecker`.

- **PR #2 (May 28 restoration & typed scaffold):** commit `4766fc36057bff30f61c970e76aabd1a85af7cef` — Workflow Run [`52476898241`](https://github.com/BenFrohman/frohmanian-tether-early-may-2026-snapshot/actions/runs/52476898241), Artifact `18126656114` (this earlier version still used `sorryAx`).
- **PR #3 (Zero `sorry` / zero `sorryAx` across all 15 built modules):** commit `f7cfd196f826fb54920ef0cd02b1d971597006bd` — Workflow Run [`52482908133`](https://github.com/BenFrohman/frohmanian-tether-early-may-2026-snapshot/actions/runs/52482908133), Artifact `18129211031`.
- **PR #4 (Proved Step 1–5 uniqueness, proved MVT Riccati bound, decomposed PDE reduction, paper & metadata):** commit `44c3d08b068f2bde00690e46269f14b352f027c9` — Workflow Run [`52488266673`](https://github.com/BenFrohman/frohmanian-tether-early-may-2026-snapshot/actions/runs/52488266673), Artifact `18131765533` (131 theorems checked across 15 modules, 0 non-standard axioms, 15/15 `leanchecker` OK, 0 `sorry_scan` hits).

Those three earlier certificate runs also skipped four built modules in the axiom audit without failing: `NS_Millennium_Proof.Definitions.FrohmanianTether`, `NS_Millennium_Proof.Skeleton.PaperOverview`, `NS_Millennium_Proof.Skeleton.UniquenessOverview`, and `NS_Millennium_Proof.Widgets.TetheredNullifier`. Those modules were still checked by the kernel checker in those runs. The current workflow audits all built modules and fails if any listed module is missing.

The three runs listed above used the Lean checker's source with one change that restricted each invocation to the exact named module. The current workflow runs the unmodified stock `leanchecker`, one module at a time.

## Provenance

- **Historical tag preserved untouched:** [`v2026.05.28-historical`](https://github.com/BenFrohman/ns-tether-conditional-regularity-lean/tree/v2026.05.28-historical) is the tag for the original May 28, 2026 snapshot in the main repository, BenFrohman/ns-tether-conditional-regularity-lean. That tag was not changed. This archive repository has no tag of its own; its archived copy was first committed in [`1304cd3`](https://github.com/BenFrohman/frohmanian-tether-early-may-2026-snapshot/commit/1304cd373c). History has never been rewritten.
- **December 29, 2026 additions:** Typed Lean 4.30.0-rc1 build, Apache 2.0 copyright headers, zero-`sorry` / zero-`sorryAx` proofs, counterexamples to pointwise projection orthogonality and C1–C3-only uniqueness, proved 5-step uniqueness + non-vacuity witness, proved MVT Riccati ODE global bound, decomposed conditional regularity reduction, CI kernel certificate workflow, `CITATION.cff`, and companion manuscript in `paper/`.

## Companion Paper

The companion LaTeX manuscript and compiled PDF are in `paper/Frohmanian_Symplectic_Tether_Conditional_Reduction.tex` and `paper/Frohmanian_Symplectic_Tether_Conditional_Reduction.pdf`.

## License & Copyright

Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.  
Released under the Apache License, Version 2.0 — see [LICENSE](LICENSE).

## Citation

If you use this repository or companion paper, please cite using [`CITATION.cff`](CITATION.cff):

```bibtex
@software{frohman2026tether_may2026_snapshot,
  author       = {Frohman, Benjamin Stanley},
  title        = {{The Frohmanian Symplectic Tether (May 2026 Snapshot): A Conditional Machine-Checked Lean 4 Reduction for 3D Navier--Stokes Regularity}},
  year         = {2026},
  month        = dec,
  version      = {1.0.0},
  license      = {Apache-2.0},
  url          = {https://github.com/BenFrohman/frohmanian-tether-early-may-2026-snapshot}
}
```

Related Zenodo records in the Frohmanian Tether lineage:
- `10.5281/zenodo.25673804` — A Stress Test of the Frohmanian Symplectic Tether Log of May 16, 2026.
- `10.5281/zenodo.24302372` (Concept DOI `10.5281/zenodo.23627609`) — `ns-tether-conditional-regularity-lean` v2.6.0.
- `10.5281/zenodo.24810517` (Concept DOI `10.5281/zenodo.23629498`) — *The Frohmanian Tether for 3D Navier–Stokes: Part I & Part II* (v2.0.1).

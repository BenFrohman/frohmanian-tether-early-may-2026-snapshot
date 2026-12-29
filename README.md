# NS_Millennium_Proof — Frohmanian Symplectic Tether (May 28 2026 Snapshot)

**Proof of Global Smoothness for the 3D Incompressible Navier–Stokes Equations**  
**The Frohmanian Symplectic Tether Theorem**

**Author:** Benjamin Stanley Frohman (@Frohmanian / Bit21)  
**Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.**

Licensed under the Apache License, Version 2.0. See [`LICENSE`](LICENSE).

This is a standalone archive of the early May 2026 Lean 4 formalization snapshot (corresponding to the v2026.05.28-historical tag / complete_implementation_2026-05-28 in the main repo).

## Key Claim (as of this snapshot)
The repository presents the complete formalization of the Frohmanian Symplectic Tether framework as resolving global regularity (smoothness) of 3D incompressible Navier–Stokes solutions. The main theorem in Modules/GlobalRegularity.lean asserts unconditional global existence and smoothness for smooth, divergence-free, finite-energy initial data.

Later public Zenodo notes and the current main branch of NS_Millennium_Proof refined this to a conditional geometric reduction with named open estimates, explicit disclaimers that it is not a completed Clay resolution, and retirement of several closing paths (e.g., degeneracy leaves the equation classical; plus-weight produces a positive source rather than a sink).

## Structure (from historical snapshot)
- ForMathlib/NS/Tether.lean — geometric definitions, TetherKernel, three conditions
- Modules/GlobalRegularity.lean — main unconditional theorem
- Modules/SymplecticTether.lean, TetheredLyapunov.lean, Uniqueness.lean, etc.

See the original repo history for full files. This archive preserves the early optimistic claim for provenance.

## Build status

```
'GlobalRegularity.frohmanian_symplectic_tether_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
checked 111 theorems across 15 modules; non-standard axiom hits: 0
scanned 16 tracked .lean files; hits: 0
```

Explicit hypothesis arguments of `GlobalRegularity.frohmanian_symplectic_tether_theorem`:
- `h_dH : ∀ ω, KineticEnergyDerivativeIsVelocity ω`
- `h_u_int : ∀ ω, Integrable (fun y => ‖velocity_from_vorticity ω y‖^2) NavierStokes3D.volume`
- `h_uniq : UniquenessOfMinimalTetherUpToScale`
- `h_global : ∀ (u₀ : AdmissibleInitialData) (ν : PositiveViscosity), GlobalRegularityFromTetheredMajorant u₀.field ν.val`

| item | file:line | status | evidence |
|---|---|---|---|
| volume_unitCube | NS_Millennium_Proof/Modules/NS_Equations.lean:116 | proved | `volume` = Lebesgue measure on unit 3-torus fundamental domain `[0, 1)³`, `volume Set.univ = 1` |
| czc_3d_pos | NS_Millennium_Proof/Modules/SymplecticTether.lean:277 | proved | `unfold CalderonZygmundConstant3D; norm_num` |
| typed viscosity and energy inputs | Modules/GlobalRegularity.lean:31 | proved | `PositiveViscosity` and `AdmissibleInitialData` close both input slots |
| projection_orthogonal_to_u (a.e.) | NS_Millennium_Proof/Modules/ForMathlib/Projection.lean:35 | proved | `Pi_u u u =ᵐ[volume] 0` for square-integrable `u` |
| Pi_u_is_the_L2_orthogonal_projection_onto_complement_of_u | NS_Millennium_Proof/Modules/ForMathlib/Projection.lean:53 | proved | `∫ pairing (Pi_u u v x) (u x) ∂volume = 0` for integrable `⟨v, u⟩` and `‖u‖²` |
| projector_orthogonality (pointwise) | NS_Millennium_Proof/Modules/ForMathlib/Projection.lean:129 | false (non-degenerate counterexample) | `projector_orthogonality_pointwise_false`: smooth div-free `u = e₀` (`∫ ‖u‖² = 1`) and `v = x₁ e₀` on unit torus |
| TetherKernel | NS_Millennium_Proof/Modules/SymplecticTether.lean:284 | proved (defined) | real integral formula using `ForMathlib.Pi_u` and `NavierStokes3D.volume` |
| tether_degeneracy | NS_Millennium_Proof/Modules/SymplecticTether.lean:323 | proved | proved from `TetherKernel` and `ForMathlib.projection_orthogonal_to_u` given `h_dH`, `h_u_int` |
| degeneracy_for_mollified_sup_norm_proxy | NS_Millennium_Proof/Modules/SymplecticTether.lean:340 | proved | proved from `tether_degeneracy` |
| tethered_reproduces_classical_euler | NS_Millennium_Proof/Modules/SymplecticTether.lean:347 | proved | proved from `tether_degeneracy` |
| uniqueness_up_to_scale_from_C1_C3_false | NS_Millennium_Proof/Modules/SymplecticTether.lean:494 | false (non-degenerate counterexample) | two nontrivial, linearly independent forms `B₁, B₂` satisfy antisymmetry + (C1)–(C3) and are not scalar multiples |
| UniquenessOfMinimalTetherUpToScale | NS_Millennium_Proof/Modules/SymplecticTether.lean:591 | named hypothesis | explicit hypothesis argument `h_uniq` |
| TetherCoadjointInvariance | NS_Millennium_Proof/Modules/SymplecticTether.lean:387 | named hypothesis | explicit named Prop |
| ClassicalJacobiIdentity | NS_Millennium_Proof/Modules/SymplecticTether.lean:402 | named hypothesis | explicit hypothesis of `tethered_jacobi_identity` |
| TetherCorrectionExpansion | NS_Millennium_Proof/Modules/SymplecticTether.lean:409 | named hypothesis | explicit hypothesis of `tethered_jacobi_identity` |
| CyclicIntegrandZero / GroupsABCVanish | NS_Millennium_Proof/Modules/SymplecticTether.lean:468 | named hypothesis | explicit hypothesis of `tethered_jacobi_identity` |
| Term1AfterIBP .. Term6AndSiblingsAfterIBP | NS_Millennium_Proof/Modules/SymplecticTether.lean:424 | named hypothesis | six explicit named Props |
| ChevalleyEilenberg2Cocycle | NS_Millennium_Proof/Modules/SymplecticTether.lean:462 | named hypothesis | explicit named Prop |
| tethered_jacobi_identity | NS_Millennium_Proof/Modules/SymplecticTether.lean:479 | proved (conditional) | proved from `ClassicalJacobiIdentity`, `TetherCorrectionExpansion`, `CyclicIntegrandZero` |
| VorticityTransportEq | NS_Millennium_Proof/Modules/NS_Equations.lean:202 | named hypothesis | explicit named Prop |
| LocalExistenceHypothesis | NS_Millennium_Proof/Modules/NS_Equations.lean:242 | named hypothesis | explicit named Prop |
| ClassicalBracketReproducesEuler | NS_Millennium_Proof/Modules/ArnoldGeometric.lean:243 | named hypothesis | explicit named Prop |
| DifferentialInequalityAfterTetherAndAbsorption | NS_Millennium_Proof/Modules/TetheredLyapunov.lean:503 | named hypothesis | explicit named Prop |
| ComparisonMajorantGlobalBound | NS_Millennium_Proof/Modules/TetheredLyapunov.lean:516 | named hypothesis | explicit named Prop |
| Lemma31UniformBoundAndContinuation | NS_Millennium_Proof/Modules/TetheredLyapunov.lean:527 | named hypothesis | explicit named Prop |
| GlobalRegularityFromTetheredMajorant | NS_Millennium_Proof/Modules/TetheredLyapunov.lean:549 | named hypothesis | explicit hypothesis argument `h_global` |

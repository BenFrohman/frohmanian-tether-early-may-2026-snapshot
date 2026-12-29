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
'GlobalRegularity.frohmanian_symplectic_tether_theorem' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
```

| item | file:line | status | evidence |
|---|---|---|---|
| czc_3d_pos | NS_Millennium_Proof/Modules/SymplecticTether.lean:265 | proved | unfold CalderonZygmundConstant3D; norm_num |
| typed viscosity and energy inputs | Modules/GlobalRegularity.lean:33 | proved | PositiveViscosity and AdmissibleInitialData supply ν.pos and u₀.energy; typed theorem has no sorry |
| projection_orthogonal_to_u | NS_Millennium_Proof/Modules/ForMathlib/Projection.lean:47 | false | projection_orthogonal_to_u_false, spike at 0; axioms [propext, Classical.choice, Quot.sound] |
| projector_orthogonality | NS_Millennium_Proof/Modules/ForMathlib/Projection.lean:62 | false | projector_orthogonality_false, constant field and ramp; axioms [propext, Classical.choice, Quot.sound] |
| Pi_u_is_the_L2_orthogonal_projection_onto_complement_of_u | NS_Millennium_Proof/Modules/ForMathlib/Projection.lean:121 | open | proof still sorry |
| uniqueness_of_minimal_tether | NS_Millennium_Proof/Modules/SymplecticTether.lean:993 | false | uniqueness_candidates_distinct: zero form and altB both satisfy the hypotheses and differ |
| uniqueness_of_minimal_tether | NS_Millennium_Proof/Modules/Uniqueness.lean:127 | open | stated as True |
| TetherKernel | NS_Millennium_Proof/Modules/SymplecticTether.lean:272 | open | definition body is sorry |
| degeneracy_for_mollified_sup_norm_proxy | NS_Millennium_Proof/Modules/SymplecticTether.lean:337 | open | stated as True |
| tether_coadjoint_invariance | NS_Millennium_Proof/Modules/SymplecticTether.lean:406 | open | stated as True |
| tethered_reproduces_classical_euler | NS_Millennium_Proof/Modules/SymplecticTether.lean:433 | open | proof is sorry |
| tethered_jacobi_identity | NS_Millennium_Proof/Modules/SymplecticTether.lean:463 | open | stated as True |
| h_cyclic_integrand_zero | NS_Millennium_Proof/Modules/SymplecticTether.lean:498 | open | stated as True |
| h_t1_after_IBP | NS_Millennium_Proof/Modules/SymplecticTether.lean:547 | open | stated as True |
| h_t2_after_IBP | NS_Millennium_Proof/Modules/SymplecticTether.lean:561 | open | stated as True |
| h_t3_after_IBP | NS_Millennium_Proof/Modules/SymplecticTether.lean:572 | open | stated as True |
| h_t4_after_IBP | NS_Millennium_Proof/Modules/SymplecticTether.lean:581 | open | stated as True |
| h_t5_after_IBP | NS_Millennium_Proof/Modules/SymplecticTether.lean:591 | open | stated as True |
| h_t6_and_symmetric_siblings | NS_Millennium_Proof/Modules/SymplecticTether.lean:598 | open | stated as True |
| h_groups_abc | NS_Millennium_Proof/Modules/SymplecticTether.lean:609 | open | stated as True |
| h_ce_cocycle | NS_Millennium_Proof/Modules/SymplecticTether.lean:620 | open | stated as True |

# Restoration of the original May 28 statements

The source is the tag `v2026.05.28-historical` in `BenFrohman/ns-tether-conditional-regularity-lean`, commit `b54ec8fe893db8edb4799d2eb4c97c28f948837c`.

## Reports

| Comparison | Before restoration (main `6b643c1`) | Current branch |
|---|---|---|
| Primary historical files | [table](main-6b643c1/declarations.md) | [table](current/declarations.md) |
| Separate complete May 28 implementation | [table](main-6b643c1/complete-implementation.md) | [table](current/complete-implementation.md) |
| Other historical Lean documents | [table](main-6b643c1/other-historical.md) | [table](current/other-historical.md) |
| Step 1–5 scaffold | [table](main-6b643c1/scaffold.md) | [table](current/scaffold.md) |

The tables include every extracted declaration: theorems, lemmas, definitions, structures, instances, notation, and exports. Lakefiles are archived but are build configuration rather than mathematical declarations. Comments and whitespace are ignored for the general comparison; restored declarations are also checked against the exact original signature text. A matching short name in another namespace is reported as a name difference.

## Restored in the active library

The later versions of these theorems were moved to separately named `_additive` theorems.

- `ArnoldGeometric.classical_bracket_reproduces_Euler` — original `NS_Millennium_Proof/Modules/ArnoldGeometric.lean:235`
- `IndependentMajorant.key_differential_inequality` — original `NS_Millennium_Proof/Modules/IndependentMajorant.lean:84`
- `IndependentMajorant.majorant_comparison_principle` — original `NS_Millennium_Proof/Modules/IndependentMajorant.lean:94`
- `IndependentMajorant.riccati_majorant_global_bound` — original `NS_Millennium_Proof/Modules/IndependentMajorant.lean:111`
- `IndependentMajorant.comparison_principle` — original `NS_Millennium_Proof/Modules/IndependentMajorant.lean:119`
- `NavierStokes3D.vorticity_transport` — original `NS_Millennium_Proof/Modules/NS_Equations.lean:149`
- `FrohmanianTether.degeneracy_for_mollified_sup_norm_proxy` — original `NS_Millennium_Proof/Modules/SymplecticTether.lean:334`
- `FrohmanianTether.integration_by_parts_on_torus` — original `NS_Millennium_Proof/Modules/SymplecticTether.lean:354`
- `FrohmanianTether.euler_energy_conservation` — original `NS_Millennium_Proof/Modules/SymplecticTether.lean:369`
- `FrohmanianTether.tether_coadjoint_invariance` — original `NS_Millennium_Proof/Modules/SymplecticTether.lean:403`
- `FrohmanianTether.tethered_jacobi_identity` — original `NS_Millennium_Proof/Modules/SymplecticTether.lean:460`
- `TetheredLyapunov.differential_inequality_after_tether_and_absorption` — original `NS_Millennium_Proof/Modules/TetheredLyapunov.lean:488`
- `TetheredLyapunov.key_differential_inequality` — original `NS_Millennium_Proof/Modules/TetheredLyapunov.lean:609`
- `TetheredLyapunov.phase_plane_analysis_of_majorant_ODE` — original `NS_Millennium_Proof/Modules/TetheredLyapunov.lean:745`
- `TetheredLyapunov.uniform_majorant_bound` — original `NS_Millennium_Proof/Modules/TetheredLyapunov.lean:889`
- `TetheredLyapunov.majorant_comparison_principle` — original `NS_Millennium_Proof/Modules/TetheredLyapunov.lean:913`
- `TetheredLyapunov.lemma_3_1_uniform_bound_and_continuation` — original `NS_Millennium_Proof/Modules/TetheredLyapunov.lean:987`
- `FrohmanianTether.step3_projection` — original `NS_Millennium_Proof/Modules/Uniqueness.lean:94`
- `FrohmanianTether.uniqueness_of_minimal_tether` — original `NS_Millennium_Proof/Modules/Uniqueness.lean:127`
- `FrohmanianTether.uniqueness_of_global_regular_solutions_placeholder` — original `NS_Millennium_Proof/Modules/Uniqueness.lean:180`
- `IndependentMajorant.lemma_3_1_uniform_bound_and_continuation` — original `NS_Millennium_Proof/Modules/IndependentMajorant.lean:50`
- `NavierStokes3D.vorticity_transport_equation` — original `NS_Millennium_Proof/Modules/NS_Equations.lean:173`
- `FrohmanianTether.step1_locality` — original `NS_Millennium_Proof/Modules/Uniqueness.lean:76`
- `FrohmanianTether.step2_degree` — original `NS_Millennium_Proof/Modules/Uniqueness.lean:86`
- `FrohmanianTether.step4_coefficient` — original `NS_Millennium_Proof/Modules/Uniqueness.lean:108`
- `FrohmanianTether.step5_higher_order` — original `NS_Millennium_Proof/Modules/Uniqueness.lean:117`
- `GlobalRegularity.vorticity_sup_norm_proxy` — original `NS_Millennium_Proof/Modules/GlobalRegularity.lean:114`
- `GlobalRegularity.satisfies_NavierStokes` — original `NS_Millennium_Proof/Modules/GlobalRegularity.lean:118`
- `FrohmanianTether.FutureMetriplecticAssumptions` — original `NS_Millennium_Proof/Modules/Assumptions.lean:112`

The restored theorem statements conclude in `True`, as they did in the historical tag. Restoring them preserves that scaffold; it does not establish the stronger claims described in the historical comments.

## Not restored as proved statements

- `GlobalRegularity.frohmanian_symplectic_tether_theorem` (`Modules/GlobalRegularity.lean:27` in the tag) is preserved word for word in a comment in the same file. The original proof used `sorry`. Its final expression `∇ · (u t x)` does not typecheck because divergence expects a vector field. The separately named proposition `original_main_statement_with_corrected_divergence` changes only that expression to `∇ · (u t) x`, and `original_main_statement_with_corrected_divergence_false` proves that this proposition is false under the current definitions, because its uniqueness clause is false. The conditional result is now `frohmanian_symplectic_tether_conditional_theorem`.
- The similarly named `frohmanian_tether_theorem` in `NS_Millennium_Proof/Modules/GlobalRegularity.lean` has the same uniqueness problem. Its original text is preserved in a comment, and the conditional result is `frohmanian_tether_conditional_theorem`.
- The root export of the original main theorem remains absent because the original theorem is not an active declaration.
- Other original statements that required `sorry`, axioms, or conflicting definitions remain changed, as listed in the current comparison. No `sorry` or new axiom was added to the active library.

## Step 5

**Our assumption, not Ben's:** `Step5HigherOrder B := ∃ c : ℝ, ∀ ω F G, B ω F G = c * TetherKernel ω F G`. This assumption was introduced by the later formalization. The conditional uniqueness result depends directly on it.

## CI

`.github/workflows/verbatim-diff.yml` fetches the historical tag, verifies the archived copies against it, checks that the committed reports are current, and fails if a restored statement or a recorded remaining difference changes. A passing workflow means the recorded comparison is accurate. It does **not** mean that the active library is identical to the historical source. The remaining differences and `Semantics.lean` still require the author's review.

Run locally:

```sh
python3 scripts/verbatim_diff.py --out-dir verbatim-diff/current --check --verify-restoration
```

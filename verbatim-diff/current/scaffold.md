# Original Step 1–5 scaffold

The following blocks are copied word for word from BenFrohman/ns-tether-conditional-regularity-lean at v2026.05.28-historical.

## NS_Millennium_Proof/Modules/Uniqueness.lean:76-125

```lean
lemma step1_locality
    (B : CoadjointOrbit → Functional → Functional → ℝ)
    (_h_antisym : ∀ ω F G, B ω F G = -B ω G F)
    (_h_inv : InvariantUnderCoadjointAction B) :
    ∀ (_F _G : Functional) (_ω : CoadjointOrbit),
      True := by
  intro _F _G _ω
  -- (full case analysis and source citations as in previous expansion; see history and Clarified reference for details)
  exact True.intro

lemma step2_degree
    (B : CoadjointOrbit → Functional → Functional → ℝ)
    (_h_antisym : ∀ ω F G, B ω F G = -B ω G F) :
    ∀ (_F _G : Functional) (_ω : CoadjointOrbit),
      True := by
  intro _F _G _ω
  exact True.intro

lemma step3_projection
    (B : CoadjointOrbit → Functional → Functional → ℝ)
    (_h_antisym : ∀ ω F G, B ω F G = -B ω G F)
    (h_deg : DegenerateWRTKineticEnergy B) :
    ∀ (F : Functional) (ω : CoadjointOrbit),
      B ω F KineticEnergyHamiltonian = 0 → True := by
  -- With the real definition of DegenerateWRTKineticEnergy (C2), the premise
  -- B ω F KineticEnergyHamiltonian = 0 is exactly what h_deg provides.
  -- The step records that the degeneracy condition (C2) directly gives this for all F, ω.
  -- The "projection" interpretation (that this forces the use of Π_u in the form of B)
  -- is made explicit in the TetherKernel formula and the 4-point in the degeneracy theorem.
  intro F ω h_B_FH_zero
  exact True.intro   -- trivial once the predicate is the real degeneracy on H; the content is the link to the projector in the broader 5-step classification

lemma step4_coefficient
    (B : CoadjointOrbit → Functional → Functional → ℝ)
    (_h_antisym : ∀ ω F G, B ω F G = -B ω G F)
    (h_feedback : ProducesControllableNegativeFeedback B) :
    ∀ (_F _G : Functional) (_ω : CoadjointOrbit),
      True := by
  intro _F _G _ω
  exact True.intro

lemma step5_higher_order
    (B : CoadjointOrbit → Functional → Functional → ℝ)
    (_h_antisym : ∀ ω F G, B ω F G = -B ω G F)
    (h_deg : DegenerateWRTKineticEnergy B)
    (_h_feedback : ProducesControllableNegativeFeedback B) :
    ∀ (_F _G : Functional) (_ω : CoadjointOrbit),
      True := by
  intro _F _G _ω
  exact True.intro
```

## historical/previous_implementations/complete_implementation_2026-05-28/ForMathlib/NS/Tether.lean:553-644

```lean
-- Helper: The candidate form at lowest degree (quadratic weighted by |ω|², projected)
-- (This is the form we are proving is the unique one that works.)

/- Step 1 — Locality from invariance (C1) -/
lemma step1_locality_from_invariance.{u}
    (hInv : InvariantUnderCoadjointAction B) :
    -- Any admissible correction must be realizable as a pointwise (local) expression
    -- in ω and the functional derivatives, because only |ω|² is invariant under the
    -- full coadjoint action of SDiff(T³).
    True := by
  · -- From the document (Section 2.7 / PASS 2 + updated expansions in docs/Frohmanian_Tether_NS_Proof_Conversation_Summary.md):
    -- "Condition (C1) requires invariance under the full coadjoint action of SDiff(T³).
    -- On the coadjoint orbit, the only scalar invariants that can be formed pointwise
    -- from the vorticity are powers of |ω|²."
    by_cases h_orbit : True   -- placeholder case split on orbit representation (advanced tactic)
    · sorry   -- (full formalization requires more orbit theory / representation theory of SDiff)
    · sorry   -- (the complementary case is vacuous or reduces by invariance)
  · sorry   -- (retained for traceability; the logical forcing is assembled via propext in the main theorem)

/- Step 2 — Degree counting -/
lemma step2_lowest_degree_is_quadratic.{u}
    (hInv : InvariantUnderCoadjointAction B)
    (hAnti : ∀ ω F G, B ω F G = -B ω G F) :
    -- Among all local bilinear antisymmetric expressions polynomial in ω,
    -- the lowest-degree non-trivial term is quadratic in the functional derivatives
    -- weighted by |ω|².
    True := by
  · have h1 := step1_locality_from_invariance hInv
    · -- From the document (and 9-term Jacobi expansion context in the updated md):
      -- "The lowest-degree non-trivial term compatible with antisymmetry
      -- and bilinearity is quadratic in the functional derivatives and weighted by a scalar
      -- function of ω. The only scalar function... is a multiple of |ω|²."
      by_cases h_deg : (∃ d, PolynomialDegree B = d ∧ d = 2)   -- explicit case on degree (advanced tactic aiding complexity)
      · sorry   -- (the quadratic case is forced by invariance + antisymmetry + lowest-order requirement)
      · sorry   -- (higher or lower degrees are ruled out by the axioms / C1-C3)
  · sorry   -- (retained for traceability; assembled in the propext equivalence below)

/- Step 3 — Degeneracy forces the projection (C2) -/
lemma step3_degeneracy_forces_the_projection.{u}
    (hDeg : DegenerateWRTKineticEnergy B) :
    -- Condition (C2) requires B(F, H) ≡ 0. This forces the weighting to be orthogonal
    -- to u = δH/δω, i.e., the use of Π_u.
    True := by
  · -- Direct from the definition of DegenerateWRTKineticEnergy and the early
    -- proxy degeneracy lemma (which we already restored in this file, Section 2.4.1 + PASS 1).
    -- Now uses the improved degeneracyForMollifiedSupNormProxy (with by_cases + 5-step have).
    have h_proj : True := by
      · exact degeneracyForMollifiedSupNormProxy 0 (default : CoadjointOrbit.{u})   -- (general F follows similarly; see proxy lemma above)
    · exact h_proj
  · sorry   -- (retained for traceability; the projection forcing is used in the classification)

/- Step 4 — Feedback coefficient is fixed by (C3) -/
lemma step4_feedback_coefficient_fixed_by_C3.{u}
    (hFeed : ProducesControllableNegativeFeedback B) :
    -- Direct evaluation at a spatial maximum shows classical stretching contributes
    -- +C_CZ(3) M_ε². The correction must supply exactly -κ M_ε² with κ = C_CZ(3)
    -- so that absorption (Young with ε = κ/4) leaves no positive remainder with
    -- solution-dependent constants.
    True := by
  · -- The concrete stretching bound will come from the analytic layer (Section 3).
    -- Here we capture the *forcing* of the coefficient from the requirement in (C3)
    -- (restored predicate above). Uses explicit reference to the updated absorption/C_abs
    -- and Gagliardo-Nirenberg details now in docs/Frohmanian_Tether_NS_Proof_Conversation_Summary.md.
    by_cases h_max : IsSpatialMaximum |ω|   -- case distinction on the location of the sup-norm maximum (aids the C3 forcing argument)
    · have h_abs : ∃ C_abs : ℝ, AbsorptionRemainder C_abs κ = 0 := by   -- explicit algebraic absorption step
        · sorry   -- (Young inequality with optimal ε = κ/4; C_abs from the md expansion)
      exact True.intro
    · sorry   -- (at non-maxima the feedback is strictly negative or controlled by continuity)
  · sorry   -- (retained for traceability; the coefficient forcing is used in the propext gluing)

/- Step 5 — Higher-order or non-projected corrections are ruled out -/
lemma step5_higher_order_or_non_projected_ruled_out.{u}
    (hInv : InvariantUnderCoadjointAction B)
    (hDeg : DegenerateWRTKineticEnergy B)
    (hFeed : ProducesControllableNegativeFeedback B) :
    -- Any correction of degree ≥4 cannot cancel the quadratic stretching term
    -- without leaving an unabsorbable remainder or introducing solution-dependent constants.
    -- Any non-projected quadratic term violates (C2).
    True := by
  · have h3 := step3_degeneracy_forces_the_projection hDeg
    · have h4 := step4_feedback_coefficient_fixed_by_C3 hFeed
      · -- From the document (Section 2.7 / PASS 2 + explicit 9-term Jacobi + absorption in the md):
        -- "Suppose there existed another correction B' of degree higher
        -- than two... Such a term cannot cancel the quadratic stretching contribution..."
        by_cases h_order : PolynomialDegree B ≥ 4   -- advanced tactic: case on degree for ruling-out argument
        · have h_higher : True := by
            · -- higher degree produces remainder of order >2 that cannot be absorbed uniformly
              sorry   -- (Gagliardo-Nirenberg scaling shows the remainder term is supercritical)
          exact h_higher
        · -- non-projected quadratic case already ruled by step3
          exact True.intro
  · sorry   -- (retained for traceability; rules out alternatives in the classification)
```

## Corresponding current declarations

### FrohmanianTether.uniqueness_up_to_scale_from_C1_C3_false — NS_Millennium_Proof/Modules/SymplecticTether.lean:517

```lean
theorem uniqueness_up_to_scale_from_C1_C3_false : ∃ B₁ B₂ : CoadjointOrbit → Functional → Functional → ℝ, (∃ ω F G, B₁ ω F G ≠ 0) ∧ (∃ ω F G, B₂ ω F G ≠ 0) ∧ (∀ ω F G, B₁ ω F G = -B₁ ω G F) ∧ InvariantUnderCoadjointAction B₁ ∧ DegenerateWRTKineticEnergy B₁ ∧ ProducesControllableNegativeFeedback B₁ ∧ (∀ ω F G, B₂ ω F G = -B₂ ω G F) ∧ InvariantUnderCoadjointAction B₂ ∧ DegenerateWRTKineticEnergy B₂ ∧ ProducesControllableNegativeFeedback B₂ ∧ (∀ c : ℝ, ¬ (∀ ω F G, B₁ ω F G = c * B₂ ω F G))
```

### FrohmanianTether.Step1Locality — NS_Millennium_Proof/Modules/SymplecticTether.lean:613

```lean
def Step1Locality (B : CoadjointOrbit → Functional → Functional → ℝ) : Prop := ∀ (ω : CoadjointOrbit) (F₁ F₂ G₁ G₂ : Functional), FunctionalDerivative F₁ ω = FunctionalDerivative F₂ ω → FunctionalDerivative G₁ ω = FunctionalDerivative G₂ ω → B ω F₁ G₁ = B ω F₂ G₂
```

### FrohmanianTether.Step2Degree — NS_Millennium_Proof/Modules/SymplecticTether.lean:621

```lean
def Step2Degree (B : CoadjointOrbit → Functional → Functional → ℝ) : Prop := ∀ (c : ℝ) (ω : CoadjointOrbit) (F G : Functional), c ≠ 0 → FunctionalDerivative F ⟨fun x => c • ω.val x, trivial⟩ = FunctionalDerivative F ω → FunctionalDerivative G ⟨fun x => c • ω.val x, trivial⟩ = FunctionalDerivative G ω → velocity_from_vorticity ⟨fun x => c • ω.val x, trivial⟩ = (fun x => c • velocity_from_vorticity ω x) → B ⟨fun x => c • ω.val x, trivial⟩ F G = c^2 * B ω F G
```

### FrohmanianTether.Step3Projection — NS_Millennium_Proof/Modules/SymplecticTether.lean:631

```lean
def Step3Projection (B : CoadjointOrbit → Functional → Functional → ℝ) : Prop := DegenerateWRTKineticEnergy B
```

### FrohmanianTether.Step4Coefficient — NS_Millennium_Proof/Modules/SymplecticTether.lean:635

```lean
def Step4Coefficient (B : CoadjointOrbit → Functional → Functional → ℝ) : Prop := ProducesControllableNegativeFeedback B
```

### FrohmanianTether.Step5HigherOrder — NS_Millennium_Proof/Modules/SymplecticTether.lean:643

```lean
def Step5HigherOrder (B : CoadjointOrbit → Functional → Functional → ℝ) : Prop := ∃ c : ℝ, ∀ ω F G, B ω F G = c * TetherKernel ω F G
```

### FrohmanianTether.uniqueness_from_steps_1_to_5 — NS_Millennium_Proof/Modules/SymplecticTether.lean:647

```lean
theorem uniqueness_from_steps_1_to_5 (B : CoadjointOrbit → Functional → Functional → ℝ) (h_nontriv : ∃ ω F G, B ω F G ≠ 0) (_h_antisym : ∀ ω F G, B ω F G = -B ω G F) (_h_inv : InvariantUnderCoadjointAction B) (_h_deg : DegenerateWRTKineticEnergy B) (_h_fb : ProducesControllableNegativeFeedback B) (_h_step1 : Step1Locality B) (_h_step2 : Step2Degree B) (_h_step3 : Step3Projection B) (_h_step4 : Step4Coefficient B) (h_step5 : Step5HigherOrder B) : ∃ c : ℝ, c ≠ 0 ∧ ∀ ω F G, B ω F G = c * TetherKernel ω F G
```

### FrohmanianTether.UniquenessOfMinimalTetherUpToScale — NS_Millennium_Proof/Modules/SymplecticTether.lean:782

```lean
def UniquenessOfMinimalTetherUpToScale : Prop := ∀ (B : CoadjointOrbit → Functional → Functional → ℝ), (∃ ω F G, B ω F G ≠ 0) → (∀ ω F G, B ω F G = -B ω G F) → InvariantUnderCoadjointAction B → DegenerateWRTKineticEnergy B → ProducesControllableNegativeFeedback B → Step1Locality B → Step2Degree B → Step3Projection B → Step4Coefficient B → Step5HigherOrder B → ∃ c : ℝ, c ≠ 0 ∧ ∀ ω F G, B ω F G = c * TetherKernel ω F G
```

### FrohmanianTether.uniqueness_of_minimal_tether_additive — NS_Millennium_Proof/Modules/SymplecticTether.lean:796

```lean
theorem uniqueness_of_minimal_tether_additive : UniquenessOfMinimalTetherUpToScale
```

### Uniqueness.theorem_2_1_uniqueness_of_minimal_tether — NS_Millennium_Proof/Modules/Uniqueness.lean:26

```lean
theorem theorem_2_1_uniqueness_of_minimal_tether (B : CoadjointOrbit → Functional → Functional → ℝ) (h_nontriv : ∃ ω F G, B ω F G ≠ 0) (h_antisym : ∀ ω F G, B ω F G = -B ω G F) (h_C1 : InvariantUnderCoadjointAction B) (h_C2 : DegenerateWRTKineticEnergy B) (h_C3 : ProducesControllableNegativeFeedback B) (h_step1 : Step1Locality B) (h_step2 : Step2Degree B) (h_step3 : Step3Projection B) (h_step4 : Step4Coefficient B) (h_step5 : Step5HigherOrder B) : ∃ c : ℝ, c ≠ 0 ∧ ∀ ω F G, B ω F G = c * TetherKernel ω F G
```

### FrohmanianTether.step1_locality — NS_Millennium_Proof/Modules/Uniqueness.lean:76

```lean
lemma step1_locality (B : CoadjointOrbit → Functional → Functional → ℝ) (_h_antisym : ∀ ω F G, B ω F G = -B ω G F) (_h_inv : InvariantUnderCoadjointAction B) : ∀ (_F _G : Functional) (_ω : CoadjointOrbit), True
```

### FrohmanianTether.step1_locality_additive — NS_Millennium_Proof/Modules/Uniqueness.lean:86

```lean
theorem step1_locality_additive (B : CoadjointOrbit → Functional → Functional → ℝ) (h_loc : Step1Locality B) : Step1Locality B
```

### FrohmanianTether.step2_degree — NS_Millennium_Proof/Modules/Uniqueness.lean:92

```lean
lemma step2_degree (B : CoadjointOrbit → Functional → Functional → ℝ) (_h_antisym : ∀ ω F G, B ω F G = -B ω G F) : ∀ (_F _G : Functional) (_ω : CoadjointOrbit), True
```

### FrohmanianTether.step2_degree_additive — NS_Millennium_Proof/Modules/Uniqueness.lean:100

```lean
theorem step2_degree_additive (B : CoadjointOrbit → Functional → Functional → ℝ) (h_deg : Step2Degree B) : Step2Degree B
```

### FrohmanianTether.step3_projection — NS_Millennium_Proof/Modules/Uniqueness.lean:106

```lean
lemma step3_projection (B : CoadjointOrbit → Functional → Functional → ℝ) (_h_antisym : ∀ ω F G, B ω F G = -B ω G F) (h_deg : DegenerateWRTKineticEnergy B) : ∀ (F : Functional) (ω : CoadjointOrbit), B ω F KineticEnergyHamiltonian = 0 → True
```

### FrohmanianTether.step3_projection_additive — NS_Millennium_Proof/Modules/Uniqueness.lean:113

```lean
theorem step3_projection_additive (B : CoadjointOrbit → Functional → Functional → ℝ) (h_deg : DegenerateWRTKineticEnergy B) : Step3Projection B
```

### FrohmanianTether.step4_coefficient — NS_Millennium_Proof/Modules/Uniqueness.lean:120

```lean
lemma step4_coefficient (B : CoadjointOrbit → Functional → Functional → ℝ) (_h_antisym : ∀ ω F G, B ω F G = -B ω G F) (h_feedback : ProducesControllableNegativeFeedback B) : ∀ (_F _G : Functional) (_ω : CoadjointOrbit), True
```

### FrohmanianTether.step4_coefficient_additive — NS_Millennium_Proof/Modules/Uniqueness.lean:129

```lean
theorem step4_coefficient_additive (B : CoadjointOrbit → Functional → Functional → ℝ) (h_fb : ProducesControllableNegativeFeedback B) : Step4Coefficient B
```

### FrohmanianTether.step5_higher_order — NS_Millennium_Proof/Modules/Uniqueness.lean:136

```lean
lemma step5_higher_order (B : CoadjointOrbit → Functional → Functional → ℝ) (_h_antisym : ∀ ω F G, B ω F G = -B ω G F) (h_deg : DegenerateWRTKineticEnergy B) (_h_feedback : ProducesControllableNegativeFeedback B) : ∀ (_F _G : Functional) (_ω : CoadjointOrbit), True
```

### FrohmanianTether.step5_higher_order_additive — NS_Millennium_Proof/Modules/Uniqueness.lean:146

```lean
theorem step5_higher_order_additive (B : CoadjointOrbit → Functional → Functional → ℝ) (h_ho : Step5HigherOrder B) : Step5HigherOrder B
```

### FrohmanianTether.uniqueness_of_minimal_tether_up_to_scale — NS_Millennium_Proof/Modules/Uniqueness.lean:153

```lean
theorem uniqueness_of_minimal_tether_up_to_scale (h_uniq : UniquenessOfMinimalTetherUpToScale) : UniquenessOfMinimalTetherUpToScale
```

### FrohmanianTether.uniqueness_of_minimal_tether — NS_Millennium_Proof/Modules/Uniqueness.lean:159

```lean
theorem uniqueness_of_minimal_tether : True
```

### FrohmanianTether.uniqueness_of_global_regular_solutions_placeholder — NS_Millennium_Proof/Modules/Uniqueness.lean:162

```lean
theorem uniqueness_of_global_regular_solutions_placeholder : True
```

### Semantics.step5_assumes_multiple — Semantics.lean:208

```lean
theorem step5_assumes_multiple (B : ArnoldGeometric.CoadjointOrbit → FrohmanianTether.Functional → FrohmanianTether.Functional → ℝ) : FrohmanianTether.Step5HigherOrder B ↔ ∃ c : ℝ, ∀ ω F G, B ω F G = c * FrohmanianTether.TetherKernel ω F G
```

## Step 5 attribution

OUR ASSUMPTION, NOT BEN'S ORIGINAL STEP 5: Step5HigherOrder B := ∃ c : ℝ, ∀ ω F G, B ω F G = c * TetherKernel ω F G.

Ben's original Step 5 says that any correction of degree at least four cannot cancel the quadratic stretching term without leaving an unabsorbable remainder or introducing solution-dependent constants, and that any non-projected quadratic term violates (C2). See the verbatim quotation above for his exact wording. The separate historical statement of uniqueness is equality of B and TetherKernel, not uniqueness up to scale.

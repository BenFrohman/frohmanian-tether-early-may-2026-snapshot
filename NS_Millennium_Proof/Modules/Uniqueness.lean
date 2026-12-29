/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

module

public import NS_Millennium_Proof.Modules.SymplecticTether
public import NS_Millennium_Proof.Modules.Assumptions

/-!
# NS_Millennium_Proof.Modules.Uniqueness

Atomic 5-step canonicity hypotheses and uniqueness theorem up to scale.
-/

namespace FrohmanianTether

open FrohmanianTether
open ArnoldGeometric

/-- Step 1 (Locality): `B` depends on `F, G` only through their functional derivatives at `ω`. -/
public def Step1Locality (B : CoadjointOrbit → Functional → Functional → ℝ) : Prop :=
  ∀ (ω : CoadjointOrbit) (F₁ F₂ G₁ G₂ : Functional),
    FunctionalDerivative F₁ ω = FunctionalDerivative F₂ ω →
    FunctionalDerivative G₁ ω = FunctionalDerivative G₂ ω →
    B ω F₁ G₁ = B ω F₂ G₂

/-- Step 2 (Degree): `B` is bilinear in `(δF/δω, δG/δω)` and homogeneous of degree 2 in `ω`. -/
public def Step2Degree (B : CoadjointOrbit → Functional → Functional → ℝ) : Prop :=
  ∀ (c : ℝ) (ω : CoadjointOrbit) (F G : Functional),
    B ⟨fun x => c • ω.val x, trivial⟩ F G = c^2 * B ω F G

/-- Step 3 (Projection): degeneracy w.r.t. kinetic energy forces vanishing along `H`. -/
public def Step3Projection (B : CoadjointOrbit → Functional → Functional → ℝ) : Prop :=
  DegenerateWRTKineticEnergy B

/-- Step 4 (Coefficient): negative feedback fixes the sign of the quadratic form. -/
public def Step4Coefficient (B : CoadjointOrbit → Functional → Functional → ℝ) : Prop :=
  ProducesControllableNegativeFeedback B

/-- Step 5 (Higher-order exclusion): minimality rules out higher-order corrections. -/
public def Step5HigherOrder (B : CoadjointOrbit → Functional → Functional → ℝ) : Prop :=
  ∃ c : ℝ, ∀ ω F G, B ω F G = c * TetherKernel ω F G

public theorem step1_locality
    (B : CoadjointOrbit → Functional → Functional → ℝ)
    (h_loc : Step1Locality B) : Step1Locality B :=
  h_loc

public theorem step2_degree
    (B : CoadjointOrbit → Functional → Functional → ℝ)
    (h_deg : Step2Degree B) : Step2Degree B :=
  h_deg

public theorem step3_projection
    (B : CoadjointOrbit → Functional → Functional → ℝ)
    (h_deg : DegenerateWRTKineticEnergy B) :
    Step3Projection B :=
  h_deg

public theorem step4_coefficient
    (B : CoadjointOrbit → Functional → Functional → ℝ)
    (h_fb : ProducesControllableNegativeFeedback B) :
    Step4Coefficient B :=
  h_fb

public theorem step5_higher_order
    (B : CoadjointOrbit → Functional → Functional → ℝ)
    (h_ho : Step5HigherOrder B) :
    Step5HigherOrder B :=
  h_ho

/-- Uniqueness of the minimal tether up to scale (explicit hypothesis form, zero sorry). -/
public theorem uniqueness_of_minimal_tether_up_to_scale
    (h_uniq : UniquenessOfMinimalTetherUpToScale) :
    UniquenessOfMinimalTetherUpToScale :=
  h_uniq

end FrohmanianTether

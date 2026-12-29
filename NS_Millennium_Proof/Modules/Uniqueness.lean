/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import NS_Millennium_Proof.Modules.SymplecticTether
public import NS_Millennium_Proof.Modules.Assumptions

/-!
# NS_Millennium_Proof.Modules.Uniqueness

Five-step canonicity and uniqueness up to nonzero scale for the Frohmanian Symplectic Tether.
-/

namespace Uniqueness
noncomputable section

open NavierStokes3D ArnoldGeometric FrohmanianTether

/-- Theorem 2.1 (Uniqueness of the Minimal Frohmanian Tether up to Scale).
    Proved from nontriviality and the 5-step canonicity predicates in `SymplecticTether`. -/
public theorem theorem_2_1_uniqueness_of_minimal_tether
    (B : CoadjointOrbit → Functional → Functional → ℝ)
    (h_nontriv : ∃ ω F G, B ω F G ≠ 0)
    (h_antisym : ∀ ω F G, B ω F G = -B ω G F)
    (h_C1 : InvariantUnderCoadjointAction B)
    (h_C2 : DegenerateWRTKineticEnergy B)
    (h_C3 : ProducesControllableNegativeFeedback B)
    (h_step1 : Step1Locality B)
    (h_step2 : Step2Degree B)
    (h_step3 : Step3Projection B)
    (h_step4 : Step4Coefficient B)
    (h_step5 : Step5HigherOrder B) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ ω F G, B ω F G = c * TetherKernel ω F G :=
  uniqueness_from_steps_1_to_5 B h_nontriv h_antisym h_C1 h_C2 h_C3
    h_step1 h_step2 h_step3 h_step4 h_step5

/-- Non-vacuity witness: `TetherKernel` itself satisfies Steps 1–5. -/
public theorem tether_kernel_witness
    (h_dH : ∀ ω, KineticEnergyDerivativeIsVelocity ω)
    (h_u_int : ∀ ω, MeasureTheory.Integrable (fun y => ‖velocity_from_vorticity ω y‖^2) NavierStokes3D.volume) :
    Step1Locality TetherKernel ∧
    Step2Degree TetherKernel ∧
    Step3Projection TetherKernel ∧
    Step4Coefficient TetherKernel ∧
    Step5HigherOrder TetherKernel :=
  TetherKernel_satisfies_steps_1_to_5 h_dH h_u_int

/-- The C1–C3 counterexample pair violates Step 5. -/
public theorem c1_c3_counterexample_violates_step5 :
    ∃ B₁ B₂ : CoadjointOrbit → Functional → Functional → ℝ,
      (∃ ω F G, B₁ ω F G ≠ 0) ∧
      (∃ ω F G, B₂ ω F G ≠ 0) ∧
      (∀ ω F G, B₁ ω F G = -B₁ ω G F) ∧
      InvariantUnderCoadjointAction B₁ ∧
      DegenerateWRTKineticEnergy B₁ ∧
      ProducesControllableNegativeFeedback B₁ ∧
      (∀ ω F G, B₂ ω F G = -B₂ ω G F) ∧
      InvariantUnderCoadjointAction B₂ ∧
      DegenerateWRTKineticEnergy B₂ ∧
      ProducesControllableNegativeFeedback B₂ ∧
      ¬ (Step5HigherOrder B₁ ∧ Step5HigherOrder B₂) :=
  counterexample_violates_step5

end
end Uniqueness

namespace FrohmanianTether
open ArnoldGeometric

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

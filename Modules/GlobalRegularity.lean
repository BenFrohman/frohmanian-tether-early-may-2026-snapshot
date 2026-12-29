/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import NS_Millennium_Proof.Modules.SymplecticTether
import NS_Millennium_Proof.Modules.Uniqueness
import NS_Millennium_Proof.Modules.TetheredLyapunov
import NS_Millennium_Proof.Modules.ArnoldGeometric
import NS_Millennium_Proof.Modules.NS_Equations

/-!
# Modules.GlobalRegularity

**Original Author:** Benjamin Stanley Frohman (@Frohmanian / Bit21)

This file is part of the original Frohmanian Symplectic Tether framework for the Navier–Stokes Millennium Problem.

# Global Regularity: Final Integration and the Frohmanian Symplectic Tether Conditional Reduction

Typed version with positive viscosity, smooth divergence-free finite-energy initial data,
proved Step 1–5 uniqueness (no standalone `h_uniq`), proved MVT Riccati phase-plane bound,
and explicit decomposed analytic hypotheses (zero sorryAx).
-/

namespace GlobalRegularity

open SymplecticTether Uniqueness TetheredLyapunov ArnoldGeometric NavierStokes3D
open MeasureTheory

/-- Positive viscosity. -/
structure PositiveViscosity where
  val : ℝ
  pos : 0 < val

/-- Finite kinetic energy of an initial field, with respect to the unit-torus volume. -/
def FiniteEnergy (u : VelocityField) : Prop := MemLp u 2 NavierStokes3D.volume

/-- Smooth, divergence-free, finite-energy initial data. -/
structure AdmissibleInitialData where
  field : VelocityField
  smooth : ContDiff ℝ ∞ field
  divfree : ∀ x, ∇ · field x = 0
  energy : FiniteEnergy field

/-! ## Main Theorem — Frohmanian Symplectic Tether Conditional Reduction Theorem -/

theorem frohmanian_symplectic_tether_theorem
    (h_dH : ∀ ω, KineticEnergyDerivativeIsVelocity ω)
    (h_u_int : ∀ ω, Integrable (fun y => ‖velocity_from_vorticity ω y‖^2) NavierStokes3D.volume)
    (h_cond : ∀ (u₀ : AdmissibleInitialData) (ν : PositiveViscosity),
      ConditionalRegularityHypotheses u₀.field ν.val) :
  ∃ (𝔗_F : CoadjointOrbit → Functional → Functional → ℝ),
    (∀ F ω, TetheredBracket F KineticEnergyHamiltonian ω = ClassicalBracket F KineticEnergyHamiltonian ω) ∧
    (∀ (B : CoadjointOrbit → Functional → Functional → ℝ),
      (∃ ω F G, B ω F G ≠ 0) →
      (∀ ω F G, B ω F G = -B ω G F) →
      InvariantUnderCoadjointAction B →
      DegenerateWRTKineticEnergy B →
      ProducesControllableNegativeFeedback B →
      Step1Locality B →
      Step2Degree B →
      Step3Projection B →
      Step4Coefficient B →
      Step5HigherOrder B →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ ω F G, B ω F G = c * 𝔗_F ω F G) ∧
    (∀ (u₀ : AdmissibleInitialData) (ν : PositiveViscosity),
      ∃ (u : ℝ → VelocityField) (p : ℝ → PressureField),
        NS_PDE u p ν.val ∧
        u 0 = u₀.field ∧
        (∀ t ≥ 0, ContDiff ℝ ∞ (u t)) ∧
        (∀ t ≥ 0, ∀ x, ∇ · (u t) x = 0)) := by
  refine ⟨TetherKernel, ?_, ?_, ?_⟩
  · intro F ω
    exact tethered_reproduces_classical_euler F ω (h_dH ω) (h_u_int ω)
  · intro B hnt ha hi hd hf hs1 hs2 hs3 hs4 hs5
    exact uniqueness_from_steps_1_to_5 B hnt ha hi hd hf hs1 hs2 hs3 hs4 hs5
  · intro u₀ ν
    exact global_regularity u₀.field ν.val u₀.divfree u₀.smooth u₀.energy ν.pos (h_cond u₀ ν)

end GlobalRegularity

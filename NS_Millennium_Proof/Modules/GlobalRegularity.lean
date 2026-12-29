/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

module

public import NS_Millennium_Proof.Modules.SymplecticTether
public import NS_Millennium_Proof.Modules.TetheredLyapunov
public import NS_Millennium_Proof.Modules.ArnoldGeometric
public import NS_Millennium_Proof.Modules.NS_Equations
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# NS_Millennium_Proof.Modules.GlobalRegularity

Assembly module for the Frohmanian Symplectic Tether framework (zero sorry).
-/

namespace GlobalRegularity

open FrohmanianTether
open TetheredLyapunov
open ArnoldGeometric
open NavierStokes3D

/-- IsSmooth is infinite differentiability via `ContDiff ℝ ⊤`. -/
public abbrev IsSmooth (f : VelocityField) : Prop := ContDiff ℝ ⊤ f

/-- Sup-norm proxy for vorticity. -/
public noncomputable def vorticity_sup_norm (ω : VorticityField) : ℝ :=
  ⨆ x, ‖ω x‖

/-- Named Prop for existence of a pressure solving `navier_stokes_eq`. -/
public def IsSolutionOfNavierStokes (u : TimeDependentVelocity) (ν : ℝ) : Prop :=
  ∃ p : TimeDependentPressure, navier_stokes_eq u p ν

/-- Main assembly theorem (explicit named hypotheses, zero sorry). -/
public theorem frohmanian_tether_theorem
    (h_dH : ∀ ω, KineticEnergyDerivativeIsVelocity ω)
    (h_u_int : ∀ ω, MeasureTheory.Integrable (fun y => ‖velocity_from_vorticity ω y‖^2) NavierStokes3D.volume)
    (h_uniq : UniquenessOfMinimalTetherUpToScale)
    (h_global : ∀ (u₀ : VelocityField) (ν : ℝ), GlobalRegularityFromTetheredMajorant u₀ ν) :
  ∃ (𝔗_F : CoadjointOrbit → Functional → Functional → ℝ),
    (∀ F ω, TetheredBracket F KineticEnergyHamiltonian ω = ClassicalBracket F KineticEnergyHamiltonian ω) ∧
    (∀ (B : CoadjointOrbit → Functional → Functional → ℝ),
      (∃ ω F G, B ω F G ≠ 0) →
      (∀ ω F G, B ω F G = -B ω G F) →
      InvariantUnderCoadjointAction B →
      DegenerateWRTKineticEnergy B →
      ProducesControllableNegativeFeedback B →
      ∃ c : ℝ, ∀ ω F G, B ω F G = c * 𝔗_F ω F G) ∧
    (∀ (u₀ : VelocityField) (ν : ℝ),
      (∀ x, div u₀ x = 0) →
      ContDiff ℝ ⊤ u₀ →
      MeasureTheory.MemLp u₀ 2 NavierStokes3D.volume →
      ν > 0 →
      ∃ (u : ℝ → VelocityField) (p : ℝ → PressureField),
        NS_PDE u p ν ∧
        u 0 = u₀ ∧
        (∀ t ≥ 0, ContDiff ℝ ⊤ (u t)) ∧
        (∀ t ≥ 0, ∀ x, div (u t) x = 0)) := by
  refine ⟨TetherKernel, ?_, ?_, ?_⟩
  · intro F ω
    exact tethered_reproduces_classical_euler F ω (h_dH ω) (h_u_int ω)
  · exact uniqueness_of_minimal_tether h_uniq
  · intro u₀ ν hdiv hsm hfin hpos
    exact global_regularity u₀ ν hdiv hsm hfin hpos (h_global u₀ ν)

/-- Global regularity for Navier–Stokes with explicit hypotheses (zero sorry). -/
public theorem global_regularity_for_NS
    (u₀ : VelocityField) (ν : ℝ)
    (h_divfree : ∀ x, div u₀ x = 0)
    (h_smooth : IsSmooth u₀)
    (h_finite_energy : MeasureTheory.MemLp u₀ 2 NavierStokes3D.volume)
    (h_pos_ν : ν > 0)
    (h_global : GlobalRegularityFromTetheredMajorant u₀ ν) :
    ∃ (u : ℝ → VelocityField) (p : ℝ → PressureField),
      NS_PDE u p ν ∧
      u 0 = u₀ ∧
      (∀ t ≥ 0, IsSmooth (u t)) ∧
      (∀ t ≥ 0, ∀ x, div (u t) x = 0) :=
  global_regularity u₀ ν h_divfree h_smooth h_finite_energy h_pos_ν h_global

end GlobalRegularity

/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

module

public import NS_Millennium_Proof.Modules.SymplecticTether
public import NS_Millennium_Proof.Modules.Uniqueness
public import NS_Millennium_Proof.Modules.TetheredLyapunov
public import NS_Millennium_Proof.Modules.ArnoldGeometric
public import NS_Millennium_Proof.Modules.NS_Equations
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# NS_Millennium_Proof.Modules.GlobalRegularity

Assembly module for the Frohmanian Symplectic Tether conditional reduction (zero sorry).
-/

namespace GlobalRegularity

open FrohmanianTether
open Uniqueness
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

-- Original aliases restored from v2026.05.28-historical.
public noncomputable abbrev vorticity_sup_norm_proxy (ω : VorticityField) : ℝ := vorticity_sup_norm ω

/-- The solution satisfies the unmodified 3D incompressible Navier–Stokes equations.
This is linked directly to the exact form `navier_stokes_eq` from Sections 1–2.1. -/
public def satisfies_NavierStokes (u : TimeDependentVelocity) (ν : ℝ) : Prop :=
  ∃ p : TimeDependentPressure, navier_stokes_eq u p ν

/-- Main assembly theorem (explicit named hypotheses, zero sorry).
    - Part 1: Euler reproduction proved from `h_dH`, `h_u_int`.
    - Part 2: Uniqueness up to nonzero scale proved from Steps 1–5 (no standalone `h_uniq`).
    - Part 3: Conditional global regularity reduced to the 4 explicit components in
      `ConditionalRegularityHypotheses` via the proved MVT Riccati phase-plane bound. -/
/-
ORIGINAL STATEMENT, copied verbatim from v2026.05.28-historical,
NS_Millennium_Proof/Modules/GlobalRegularity.lean. Not proved in this library:
its uniqueness clause is false under the current definitions.

theorem frohmanian_tether_theorem :  -- canonical name per Frohmanian_Tether_Naming_Symbol_Standard.md (table (9).csv)
  ∃ (𝔗_F : CoadjointOrbit → Functional → Functional → ℝ),
    (∀ F ω, TetheredBracket F KineticEnergyHamiltonian ω = ClassicalBracket F KineticEnergyHamiltonian ω) ∧
    (∀ (B : CoadjointOrbit → Functional → Functional → ℝ),
      (∀ ω F G, B ω F G = -B ω G F) →
      InvariantUnderCoadjointAction B →
      DegenerateWRTKineticEnergy B →
      ProducesControllableNegativeFeedback B →
      ∀ ω F G, B ω F G = 𝔗_F ω F G) ∧
    (∀ (u₀ : VelocityField) (ν : ℝ),
      (∀ x, div u₀ x = 0) →
      ContDiff ℝ ⊤ u₀ →
      ∃ (u : ℝ → VelocityField) (p : ℝ → PressureField),
        NS_PDE u p ν ∧
        u 0 = u₀ ∧
        (∀ t ≥ 0, True) ∧   -- smoothness upgrade (C^∞) is the classical BKM + parabolic regularity black box
                            -- delivered after the a-priori vorticity bound from the tether + majorant
        (∀ t ≥ 0, ∀ x, div (u t) x = 0))
-/

public theorem frohmanian_tether_conditional_theorem
    (h_dH : ∀ ω, KineticEnergyDerivativeIsVelocity ω)
    (h_u_int : ∀ ω, MeasureTheory.Integrable (fun y => ‖velocity_from_vorticity ω y‖^2) NavierStokes3D.volume)
    (h_cond : ∀ (u₀ : VelocityField) (ν : ℝ), ConditionalRegularityHypotheses u₀ ν) :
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
  · intro B hnt ha hi hd hf hs1 hs2 hs3 hs4 hs5
    exact uniqueness_from_steps_1_to_5 B hnt ha hi hd hf hs1 hs2 hs3 hs4 hs5
  · intro u₀ ν hdiv hsm hfin hpos
    exact global_regularity u₀ ν hdiv hsm hfin hpos (h_cond u₀ ν)

/-- Global regularity for Navier–Stokes with explicit decomposed hypotheses (zero sorry). -/
public theorem global_regularity_for_NS
    (u₀ : VelocityField) (ν : ℝ)
    (h_divfree : ∀ x, div u₀ x = 0)
    (h_smooth : IsSmooth u₀)
    (h_finite_energy : MeasureTheory.MemLp u₀ 2 NavierStokes3D.volume)
    (h_pos_ν : ν > 0)
    (h_cond : ConditionalRegularityHypotheses u₀ ν) :
    ∃ (u : ℝ → VelocityField) (p : ℝ → PressureField),
      NS_PDE u p ν ∧
      u 0 = u₀ ∧
      (∀ t ≥ 0, IsSmooth (u t)) ∧
      (∀ t ≥ 0, ∀ x, div (u t) x = 0) :=
  global_regularity u₀ ν h_divfree h_smooth h_finite_energy h_pos_ν h_cond

end GlobalRegularity

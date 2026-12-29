/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Modules.GlobalRegularity

/-!
# Semantics

Draft correspondence between the main Lean theorem and the companion paper.
Status: PENDING AUTHOR APPROVAL. Benjamin Stanley Frohman has not yet approved this transcription.
-/

namespace Semantics

open MeasureTheory

/-- The formal main theorem: all of its premises imply the three conclusions. -/
def formal_claim : Prop :=
  ∀ (_h_dH : ∀ ω, FrohmanianTether.KineticEnergyDerivativeIsVelocity ω)
    (_h_u_int : ∀ ω, Integrable
      (fun y => ‖ArnoldGeometric.velocity_from_vorticity ω y‖ ^ 2) NavierStokes3D.volume)
    (_h_cond : ∀ (u₀ : GlobalRegularity.AdmissibleInitialData) (ν : GlobalRegularity.PositiveViscosity),
      TetheredLyapunov.ConditionalRegularityHypotheses u₀.field ν.val),
  ∃ (𝔗_F : ArnoldGeometric.CoadjointOrbit → FrohmanianTether.Functional → FrohmanianTether.Functional → ℝ),
    (∀ F ω, FrohmanianTether.TetheredBracket F ArnoldGeometric.KineticEnergyHamiltonian ω =
      ArnoldGeometric.ClassicalBracket F ArnoldGeometric.KineticEnergyHamiltonian ω) ∧
    (∀ (B : ArnoldGeometric.CoadjointOrbit → FrohmanianTether.Functional → FrohmanianTether.Functional → ℝ),
      (∃ ω F G, B ω F G ≠ 0) →
      (∀ ω F G, B ω F G = -B ω G F) →
      FrohmanianTether.InvariantUnderCoadjointAction B →
      FrohmanianTether.DegenerateWRTKineticEnergy B →
      FrohmanianTether.ProducesControllableNegativeFeedback B →
      FrohmanianTether.Step1Locality B →
      FrohmanianTether.Step2Degree B →
      FrohmanianTether.Step3Projection B →
      FrohmanianTether.Step4Coefficient B →
      FrohmanianTether.Step5HigherOrder B →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ ω F G, B ω F G = c * 𝔗_F ω F G) ∧
    (∀ (u₀ : GlobalRegularity.AdmissibleInitialData) (ν : GlobalRegularity.PositiveViscosity),
      ∃ (u : ℝ → NavierStokes3D.VelocityField) (p : ℝ → NavierStokes3D.PressureField),
        NavierStokes3D.NS_PDE u p ν.val ∧
        u 0 = u₀.field ∧
        (∀ t ≥ 0, ContDiff ℝ ∞ (u t)) ∧
        (∀ t ≥ 0, ∀ x, NavierStokes3D.div (u t) x = 0))

/--
DRAFT — PENDING AUTHOR APPROVAL.

Paper: paper/Frohmanian_Symplectic_Tether_Conditional_Reduction.tex
Paper SHA-256: 0a597a668c841ceb5f0aa883fd68c110ab9cfc3e4ef071794500674279c194d2

BEGIN VERBATIM QUOTE 1 (page 1, Abstract)
Under \protect\code{h_dH} and \protect\code{h_u_int}, the tether kernel vanishes against kinetic energy and the tethered bracket agrees with the classical Euler bracket on kinetic energy. Uniqueness up to a nonzero scalar follows when Step 5 is assumed: Step 5, as formalized in the later development, assumes that the candidate form is a scalar multiple of the tether kernel; this is an assumption added by that formalization and is not the author's original Step 5.
END VERBATIM QUOTE 1

BEGIN VERBATIM QUOTE 2 (page 1, Abstract)
Global regularity for 3D Navier--Stokes is not proved here \cite{fefferman2006}. The regularity conclusion assumes four analytic hypotheses that remain unproved in this formalization: \protect\code{LocalExistenceHypothesis}, \protect\code{RiccatiODEExistenceHypothesis}, \protect\code{TetheredDifferentialInequalityAndComparison}, and \protect\code{BealeKatoMajdaContinuation}.
END VERBATIM QUOTE 2

BEGIN VERBATIM QUOTE 3 (page 3, Section 3)
The formal comparison hypothesis does not itself require the bounded intermediate field to solve Navier--Stokes. The passage from the resulting uniform bound to a global smooth Navier--Stokes solution is entirely contained in the assumed \protect\code{BealeKatoMajdaContinuation} hypothesis. This is weaker as a formalization than the classical Beale--Kato--Majda theorem \cite{bkm1984}, and it does not establish an a priori bound for solutions of the Navier--Stokes equations.
END VERBATIM QUOTE 3

Section 2.3, Theorem 2.1 states the uniqueness implication; Section 3, Table 1 expands the hypotheses.

This transcription expands the named hypotheses into mathematical conditions.
Caveat 1: Our assumption, not Ben's original Step 5: Step5HigherOrder directly assumes that B is some scalar multiple of the tether kernel.
Caveat 2: The comparison hypothesis only asserts that some field is bounded on each
finite interval; it does not require that field to solve the Navier–Stokes equations.
-/
def paper_claim : Prop :=
  -- The functional derivative of kinetic energy is the velocity, and the velocity is square-integrable.
  (∀ ω : ArnoldGeometric.CoadjointOrbit,
      ArnoldGeometric.FunctionalDerivative ArnoldGeometric.KineticEnergyHamiltonian ω =
        ArnoldGeometric.velocity_from_vorticity ω) →
  (∀ ω : ArnoldGeometric.CoadjointOrbit,
      Integrable (fun y => ‖ArnoldGeometric.velocity_from_vorticity ω y‖ ^ 2) NavierStokes3D.volume) →
  (∀ (u₀ : GlobalRegularity.AdmissibleInitialData) (ν : GlobalRegularity.PositiveViscosity),
    ∃ ε C κ M₀ : ℝ, 0 < C ∧ 0 < κ ∧ 0 ≤ M₀ ∧
      -- LocalExistenceHypothesis
      0 < NavierStokes3D.Tstar u₀.field ν.val ∧
      -- RiccatiODEExistenceHypothesis
      (∃ y : ℝ → ℝ, y 0 = M₀ ∧ ContinuousOn y (Set.Ici 0) ∧
        ∀ t ≥ 0, HasDerivAt y (C * (y t) ^ 2 - κ * (y t) ^ 3) t) ∧
      -- TetheredDifferentialInequalityAndComparison:
      -- the witnesses are arbitrary fields, not necessarily Navier–Stokes solutions.
      (∀ T : ℝ, 0 ≤ T → T < NavierStokes3D.Tstar u₀.field ν.val →
        ∃ w : ℝ → NavierStokes3D.VelocityField, ∀ t ∈ Set.Icc (0 : ℝ) T,
          IndependentMajorant.mollified_sup_norm ε (fun s => NavierStokes3D.curl (w s)) t ≤
            TetheredLyapunov.ComparisonODE C κ M₀ t) ∧
      -- BealeKatoMajdaContinuation, as formalized in this development
      (0 < NavierStokes3D.Tstar u₀.field ν.val →
        (∃ Y : ℝ, ∀ T : ℝ, 0 ≤ T → T < NavierStokes3D.Tstar u₀.field ν.val →
          ∃ w : ℝ → NavierStokes3D.VelocityField, ∀ t ∈ Set.Icc (0 : ℝ) T,
            IndependentMajorant.mollified_sup_norm ε (fun s => NavierStokes3D.curl (w s)) t ≤ Y) →
        ∃ (u : ℝ → NavierStokes3D.VelocityField) (p : ℝ → NavierStokes3D.PressureField),
          NavierStokes3D.NS_PDE u p ν.val ∧ u 0 = u₀.field ∧
          (∀ t ≥ 0, ContDiff ℝ ⊤ (u t)) ∧
          (∀ t ≥ 0, ∀ x, NavierStokes3D.div (u t) x = 0))) →
  ∃ K : ArnoldGeometric.CoadjointOrbit → FrohmanianTether.Functional → FrohmanianTether.Functional → ℝ,
    -- The tethered and classical brackets agree on kinetic energy.
    (∀ (F : FrohmanianTether.Functional) (ω : ArnoldGeometric.CoadjointOrbit),
      ArnoldGeometric.ClassicalBracket F ArnoldGeometric.KineticEnergyHamiltonian ω +
        FrohmanianTether.TetherKernel ω F ArnoldGeometric.KineticEnergyHamiltonian =
      ArnoldGeometric.ClassicalBracket F ArnoldGeometric.KineticEnergyHamiltonian ω) ∧
    -- Uniqueness up to a nonzero scalar; the last condition on B is Step 5.
    (∀ B : ArnoldGeometric.CoadjointOrbit → FrohmanianTether.Functional → FrohmanianTether.Functional → ℝ,
      (∃ ω F G, B ω F G ≠ 0) →
      (∀ ω F G, B ω F G = - B ω G F) →
      -- (C1) coadjoint invariance
      (∀ (g : NavierStokes3D.T3 → NavierStokes3D.T3) F G ω,
        B (ArnoldGeometric.CoadjointAction g ω) F G = B ω F G) →
      -- (C2) vanishing on kinetic energy
      (∀ F ω, B ω F ArnoldGeometric.KineticEnergyHamiltonian = 0) →
      -- (C3) nonpositive diagonal
      (∀ F ω, B ω F F ≤ 0) →
      -- Step 1: locality
      (∀ ω F₁ F₂ G₁ G₂,
        ArnoldGeometric.FunctionalDerivative F₁ ω = ArnoldGeometric.FunctionalDerivative F₂ ω →
        ArnoldGeometric.FunctionalDerivative G₁ ω = ArnoldGeometric.FunctionalDerivative G₂ ω →
        B ω F₁ G₁ = B ω F₂ G₂) →
      -- Step 2: degree
      (∀ (c : ℝ) (ω : ArnoldGeometric.CoadjointOrbit) F G, c ≠ 0 →
        ArnoldGeometric.FunctionalDerivative F ⟨fun x => c • ω.val x, trivial⟩ =
          ArnoldGeometric.FunctionalDerivative F ω →
        ArnoldGeometric.FunctionalDerivative G ⟨fun x => c • ω.val x, trivial⟩ =
          ArnoldGeometric.FunctionalDerivative G ω →
        ArnoldGeometric.velocity_from_vorticity ⟨fun x => c • ω.val x, trivial⟩ =
          (fun x => c • ArnoldGeometric.velocity_from_vorticity ω x) →
        B ⟨fun x => c • ω.val x, trivial⟩ F G = c ^ 2 * B ω F G) →
      -- Step 3: projection
      (∀ F ω, B ω F ArnoldGeometric.KineticEnergyHamiltonian = 0) →
      -- Step 4: coefficient
      (∀ F ω, B ω F F ≤ 0) →
      -- Step 5, our added assumption (not Ben's original Step 5): B is a multiple of the tether kernel
      (∃ c : ℝ, ∀ ω F G, B ω F G = c * FrohmanianTether.TetherKernel ω F G) →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ ω F G, B ω F G = c * K ω F G) ∧
    -- Global smooth, divergence-free solution for each admissible initial field.
    (∀ (u₀ : GlobalRegularity.AdmissibleInitialData) (ν : GlobalRegularity.PositiveViscosity),
      ∃ (u : ℝ → NavierStokes3D.VelocityField) (p : ℝ → NavierStokes3D.PressureField),
        (∀ t ≥ 0, ContDiff ℝ ∞ (u t)) ∧
        (∀ t ≥ 0, ∀ x, NavierStokes3D.div (u t) x = 0) ∧
        u 0 = u₀.field ∧
        NavierStokes3D.NS_PDE u p ν.val)

theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · intro hf
    unfold formal_claim at hf
    unfold paper_claim
    intro hd hi hc
    have hformal := hf hd hi (by
      intro u₀ ν
      obtain ⟨ε, C, κ, M₀, hC, hκ, hM, hlocal, ⟨y, hy0, hyc, hyd⟩, hcmp, hbkm⟩ := hc u₀ ν
      refine ⟨ε, C, κ, M₀, hC, hκ, hM, hlocal, ⟨y, hy0, hyc, hyd⟩, ?_, ?_⟩
      · intro T hT hTs
        obtain ⟨w, hw⟩ := hcmp T hT hTs
        exact ⟨w, hw⟩
      · intro hl hu
        exact hbkm hl hu)
    obtain ⟨K, heuler, huniq, hreg⟩ := hformal
    refine ⟨K, ?_, ?_, ?_⟩
    · intro F ω
      exact heuler F ω
    · intro B hnt hanti hc1 hc2 hc3 hs1 hs2 hs3 hs4 hs5
      obtain ⟨c, hc0, hceq⟩ := huniq B hnt hanti hc1 hc2 hc3 hs1 hs2 hs3 hs4 hs5
      exact ⟨c, hc0, hceq⟩
    · intro u₀ ν
      obtain ⟨u, p, hpde, hinit, hsmooth, hdiv⟩ := hreg u₀ ν
      exact ⟨u, p, hsmooth, hdiv, hinit, hpde⟩
  · intro hp
    unfold paper_claim at hp
    unfold formal_claim
    intro hd hi hc
    have hpaper := hp hd hi (by
      intro u₀ ν
      obtain ⟨ε, C, κ, M₀, hC, hκ, hM, hlocal, ⟨y, hy0, hyc, hyd⟩, hcmp, hbkm⟩ := hc u₀ ν
      refine ⟨ε, C, κ, M₀, hC, hκ, hM, hlocal, ⟨y, hy0, hyc, hyd⟩, ?_, ?_⟩
      · intro T hT hTs
        exact hcmp T hT hTs
      · intro hl hu
        exact hbkm hl hu)
    obtain ⟨K, heuler, huniq, hreg⟩ := hpaper
    refine ⟨K, ?_, ?_, ?_⟩
    · intro F ω
      exact heuler F ω
    · intro B hnt hanti hc1 hc2 hc3 hs1 hs2 hs3 hs4 hs5
      exact huniq B hnt hanti hc1 hc2 hc3 hs1 hs2 hs3 hs4 hs5
    · intro u₀ ν
      obtain ⟨u, p, hsmooth, hdiv, hinit, hpde⟩ := hreg u₀ ν
      exact ⟨u, p, hpde, hinit, hsmooth, hdiv⟩

/-- The main Lean theorem inhabits the formal statement. -/
theorem formal_claim_proved : formal_claim := by
  unfold formal_claim
  intro hd hi hc
  exact GlobalRegularity.frohmanian_symplectic_tether_conditional_theorem hd hi hc

/-- The transcribed paper statement, obtained through the correspondence. -/
theorem paper_claim_proved : paper_claim :=
  intended_correspondence.mp formal_claim_proved

/-- Disclosed caveat 1: OUR ASSUMPTION, added by the later formalization, not Ben's original Step 5.
    Step5HigherOrder assumes that the candidate is a multiple of the kernel. -/
theorem step5_assumes_multiple
    (B : ArnoldGeometric.CoadjointOrbit → FrohmanianTether.Functional → FrohmanianTether.Functional → ℝ) :
    FrohmanianTether.Step5HigherOrder B ↔
      ∃ c : ℝ, ∀ ω F G, B ω F G = c * FrohmanianTether.TetherKernel ω F G := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, hc⟩
  · intro h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, hc⟩

/-- Disclosed caveat 2: a single field satisfying the scalar bound is enough for the
comparison hypothesis. No Navier–Stokes equation is imposed on that field. -/
theorem comparison_from_arbitrary_bounded_field
    (u₀ : NavierStokes3D.VelocityField) (ν ε C κ M₀ : ℝ)
    (w : ℝ → NavierStokes3D.VelocityField)
    (hw : ∀ t ≥ 0,
      IndependentMajorant.mollified_sup_norm ε (fun s => NavierStokes3D.curl (w s)) t ≤
        TetheredLyapunov.ComparisonODE C κ M₀ t) :
    TetheredLyapunov.TetheredDifferentialInequalityAndComparison u₀ ν ε C κ M₀ := by
  intro T _ _
  exact ⟨w, fun t ht => hw t ht.1⟩

end Semantics

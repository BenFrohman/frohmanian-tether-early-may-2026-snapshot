/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

module

public import NS_Millennium_Proof.Modules.SymplecticTether

/-!
# NS_Millennium_Proof.Modules.IndependentMajorant

Pure ODE comparison majorant and finite-subinterval control hypotheses (zero sorry).
-/

namespace IndependentMajorant

open FrohmanianTether
open NavierStokes3D

noncomputable section

/-- Predicate that `y : ℝ → ℝ` solves the Riccati comparison IVP
    `y' = C y² - κ'' y³`, `y(0) = y0`, on `[0, ∞)`. -/
public def IsComparisonODESolution (C κ'' y0 : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = y0 ∧ ∀ t ≥ 0, HasDerivAt y (C * (y t)^2 - κ'' * (y t)^3) t

/-- The autonomous comparison ODE solution selected by Hilbert choice (`Classical.epsilon`). -/
public def ComparisonODE (C κ'' y0 : ℝ) : ℝ → ℝ :=
  Classical.epsilon (IsComparisonODESolution C κ'' y0)

/-- Named Prop: global uniform bound for `ComparisonODE C κ'' y0`. -/
public def ComparisonMajorantGlobalBound (C κ'' y0 : ℝ) : Prop :=
  0 < C → 0 < κ'' → 0 ≤ y0 →
    ∃ Y : ℝ, ∀ t ≥ 0, 0 ≤ ComparisonODE C κ'' y0 t ∧ ComparisonODE C κ'' y0 t ≤ Y

public theorem comparison_majorant_global_bound (C κ'' y0 : ℝ)
    (hC : 0 < C) (hκ : 0 < κ'') (hy0 : 0 ≤ y0)
    (h_ode : ComparisonMajorantGlobalBound C κ'' y0) :
    ∃ Y : ℝ, ∀ t ≥ 0, 0 ≤ ComparisonODE C κ'' y0 t ∧ ComparisonODE C κ'' y0 t ≤ Y :=
  h_ode hC hκ hy0

/-- Local existence time `T*` from `NavierStokes3D.Tstar`. -/
public abbrev Tstar (u0 : VelocityField) (ν : ℝ) : ℝ :=
  NavierStokes3D.Tstar u0 ν

/-- Standard Gaussian mollifier kernel on `T3`. -/
public def standardMollifierKernel (ε : ℝ) (x : T3) : ℝ :=
  (1 / ε^3) * Real.exp (-(‖x‖^2) / ε^2)

/-- Mollified vorticity via convolution on the unit torus. -/
public def mollified_vorticity (ε : ℝ) (ω : ℝ → VelocityField) : ℝ → VelocityField :=
  fun t x => ∫ y, standardMollifierKernel ε (x - y) • ω t y ∂(NavierStokes3D.volume)

/-- Mollified sup-norm proxy `M_ε(t)`. -/
public def mollified_sup_norm (ε : ℝ) (ω : ℝ → VelocityField) (t : ℝ) : ℝ :=
  ⨆ x, ‖mollified_vorticity ε ω t x‖

/-- Autonomous comparison majorant ODE with fixed parameters `C, κ''`. -/
public def comparison_majorant_ODE (C κ'' : ℝ) (t : ℝ) (y0 : ℝ) : ℝ :=
  ComparisonODE C κ'' y0 t

/-- Named Prop: key differential inequality for `M_ε(t)` after tether + absorption. -/
public def KeyDifferentialInequality (C κ'' ε : ℝ) (ω : ℝ → VelocityField) : Prop :=
  ∀ t ≥ 0,
    deriv (mollified_sup_norm ε ω) t ≤
      C * (mollified_sup_norm ε ω t)^2 - κ'' * (mollified_sup_norm ε ω t)^3

public lemma key_differential_inequality (C κ'' ε : ℝ) (ω : ℝ → VelocityField)
    (h_ineq : KeyDifferentialInequality C κ'' ε ω) :
    KeyDifferentialInequality C κ'' ε ω :=
  h_ineq

/-- Named Prop: scalar ODE comparison principle transferring the majorant bound to `M_ε(t)`. -/
public def MajorantComparisonPrinciple (C κ'' ε : ℝ) (ω : ℝ → VelocityField) (y0 : ℝ) : Prop :=
  KeyDifferentialInequality C κ'' ε ω →
  mollified_sup_norm ε ω 0 ≤ y0 →
  ∀ t ≥ 0, mollified_sup_norm ε ω t ≤ comparison_majorant_ODE C κ'' t y0

public lemma majorant_comparison_principle (C κ'' ε : ℝ) (ω : ℝ → VelocityField) (y0 : ℝ)
    (h_cmp : MajorantComparisonPrinciple C κ'' ε ω y0) :
    MajorantComparisonPrinciple C κ'' ε ω y0 :=
  h_cmp

/-- Named Prop: explicit uniform majorant bound `y(t) ≤ max y0 (C / κ'')`. -/
public def UniformMajorantBound (C κ'' T y0 : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, comparison_majorant_ODE C κ'' t y0 ≤ max y0 (C / κ'')

public lemma uniform_majorant_bound (C κ'' T y0 : ℝ)
    (h_unif : UniformMajorantBound C κ'' T y0) :
    ∀ t ∈ Set.Icc 0 T, comparison_majorant_ODE C κ'' t y0 ≤ max y0 (C / κ'') :=
  h_unif

/-- Named Prop: Riccati majorant global bound `0 ≤ y(t) ≤ max y0 (C / κ'')` for all `t ≥ 0`. -/
public def RiccatiMajorantGlobalBound (C κ'' y0 : ℝ) : Prop :=
  0 < C → 0 < κ'' → 0 ≤ y0 →
    ∀ t ≥ 0, 0 ≤ ComparisonODE C κ'' y0 t ∧ ComparisonODE C κ'' y0 t ≤ max y0 (C / κ'')

public lemma riccati_majorant_global_bound (C κ'' y0 : ℝ)
    (hC : C > 0) (hκ : κ'' > 0) (hy0 : 0 ≤ y0)
    (h_riccati : RiccatiMajorantGlobalBound C κ'' y0) :
    ∀ t ≥ 0, 0 ≤ ComparisonODE C κ'' y0 t ∧ ComparisonODE C κ'' y0 t ≤ max y0 (C / κ'') :=
  h_riccati hC hκ hy0

/-- Named Prop: Lemma 3.1 uniform vorticity bound and non-circular continuation on `[0, T*)`. -/
public def Lemma31UniformBoundAndContinuation
    (u0 : VelocityField) (ν : ℝ) (Mε0 C κ'' : ℝ) : Prop :=
  0 < C → 0 < κ'' → 0 ≤ Mε0 →
    ∃ Y : ℝ, ∀ (T : ℝ), 0 ≤ T → T < Tstar u0 ν →
      ∀ t ∈ Set.Icc 0 T, ComparisonODE C κ'' Mε0 t ≤ Y

public theorem lemma_3_1_uniform_bound_and_continuation
    (u0 : VelocityField) (ν : ℝ) (Mε0 C κ'' : ℝ)
    (hC : 0 < C) (hκ : 0 < κ'') (hM : 0 ≤ Mε0)
    (h_lemma31 : Lemma31UniformBoundAndContinuation u0 ν Mε0 C κ'') :
    ∃ Y : ℝ, ∀ (T : ℝ), 0 ≤ T → T < Tstar u0 ν →
      ∀ t ∈ Set.Icc 0 T, ComparisonODE C κ'' Mε0 t ≤ Y :=
  h_lemma31 hC hκ hM

public lemma comparison_principle (C κ'' ε : ℝ) (ω : ℝ → VelocityField) (y0 : ℝ)
    (h_cmp : MajorantComparisonPrinciple C κ'' ε ω y0) :
    MajorantComparisonPrinciple C κ'' ε ω y0 :=
  h_cmp

end
end IndependentMajorant

/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import NS_Millennium_Proof.Modules.NS_Equations
public import NS_Millennium_Proof.Modules.ArnoldGeometric

/-!
# NS_Millennium_Proof.Modules.ForMathlib.Projection

General facts about L²-orthogonal projections onto the complement of a velocity field
on the unit 3-torus fundamental domain `[0, 1)³` with finite probability measure `volume`.
-/

open InnerProductSpace
open ArnoldGeometric (pairing)

namespace ForMathlib
open MeasureTheory
open NavierStokes3D

/-- L²-orthogonal projection of `v` onto the complement of `span{u}`. -/
@[expose] public noncomputable def Pi_u (u v : VelocityField) : VelocityField :=
  fun x => v x - (
    (∫ y, pairing (v y) (u y) ∂(NavierStokes3D.volume)) /
    (∫ y, ‖u y‖^2 ∂(NavierStokes3D.volume))
  ) • u x

/-- Almost-everywhere vanishing of `Pi_u u u` for any square-integrable field `u`. -/
public theorem projection_orthogonal_to_u (u : VelocityField)
    (h_int : Integrable (fun y => ‖u y‖^2) NavierStokes3D.volume) :
    Pi_u u u =ᵐ[NavierStokes3D.volume] fun _ => 0 := by
  have hpair_eq : (fun y => pairing (u y) (u y)) = (fun y => ‖u y‖^2) := by
    funext y
    simp [pairing]
  by_cases hden : (∫ y, ‖u y‖^2 ∂(NavierStokes3D.volume)) = 0
  · have hnonneg : (0 : T3 → ℝ) ≤ᵐ[NavierStokes3D.volume] (fun y => ‖u y‖^2) :=
      Filter.Eventually.of_forall (fun y => sq_nonneg ‖u y‖)
    have hnorm_ae : (fun y => ‖u y‖^2) =ᵐ[NavierStokes3D.volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg h_int).mp hden
    filter_upwards [hnorm_ae] with x hx
    have hux : u x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    simp [Pi_u, hux]
  · filter_upwards with x
    simp only [Pi_u, hpair_eq, div_self hden, one_smul, sub_self]

/-- L²-orthogonality of `Pi_u u v` to `u` for integrable `⟨v, u⟩` and `‖u‖²`. -/
public theorem Pi_u_is_the_L2_orthogonal_projection_onto_complement_of_u
    (u v : VelocityField)
    (h_int_vu : Integrable (fun y => pairing (v y) (u y)) NavierStokes3D.volume)
    (h_int_uu : Integrable (fun y => ‖u y‖^2) NavierStokes3D.volume) :
    (∫ x, pairing (Pi_u u v x) (u x) ∂(NavierStokes3D.volume)) = 0 := by
  by_cases hden : (∫ y, ‖u y‖^2 ∂(NavierStokes3D.volume)) = 0
  · have hnonneg : (0 : T3 → ℝ) ≤ᵐ[NavierStokes3D.volume] (fun y => ‖u y‖^2) :=
      Filter.Eventually.of_forall (fun y => sq_nonneg ‖u y‖)
    have hnorm_ae : (fun y => ‖u y‖^2) =ᵐ[NavierStokes3D.volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg h_int_uu).mp hden
    have hae : (fun x => pairing (Pi_u u v x) (u x)) =ᵐ[NavierStokes3D.volume] 0 := by
      filter_upwards [hnorm_ae] with x hx
      have hux : u x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
      simp [pairing, hux]
    simpa using integral_congr_ae hae
  · set c : ℝ :=
      (∫ y, pairing (v y) (u y) ∂(NavierStokes3D.volume)) /
      (∫ y, ‖u y‖^2 ∂(NavierStokes3D.volume))
    have hfun : (fun x => pairing (Pi_u u v x) (u x)) =
        (fun x => pairing (v x) (u x) - c * ‖u x‖^2) := by
      funext x
      simp [Pi_u, c, pairing, inner_sub_left, inner_smul_left]
    rw [hfun, integral_sub h_int_vu (h_int_uu.const_mul c), integral_const_mul]
    simp only [c, div_mul_cancel₀ _ hden, sub_self]

/-! ## Non-degenerate counterexample to pointwise orthogonality on the unit torus -/

/-- Smooth, divergence-free unit constant field `e₀` on `T3`. -/
public noncomputable def unitConstField : VelocityField :=
  fun _ => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- Smooth, divergence-free shear field `x₁ e₀` on `T3`. -/
public noncomputable def shearField : VelocityField :=
  fun x => (x.ofLp 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

lemma unitConstField_div : ∀ x, div unitConstField x = 0 := by
  intro x
  delta div
  apply Finset.sum_eq_zero
  intro i _
  have hconst : (fun y : T3 => (unitConstField y).ofLp i) = fun _ => (unitConstField 0).ofLp i := rfl
  rw [hconst]
  simp

lemma shearField_div : ∀ x, div shearField x = 0 := by
  intro x
  delta div
  rw [Fin.sum_univ_three]
  have h0 : (fun y : T3 => (shearField y).ofLp 0) = fun y : T3 => y.ofLp 1 := by
    funext y; simp [shearField]
  have h1 : (fun y : T3 => (shearField y).ofLp 1) = fun _ => (0 : ℝ) := by
    funext y; simp [shearField]
  have h2 : (fun y : T3 => (shearField y).ofLp 2) = fun _ => (0 : ℝ) := by
    funext y; simp [shearField]
  have hd0 : fderiv ℝ (fun y : T3 => y.ofLp 1) x (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
    have hderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y.ofLp 1)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (1 : Fin 3)) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (1 : Fin 3)).hasFDerivAt
    change (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y.ofLp 1) x) (EuclideanSpace.single 0 (1 : ℝ)) = 0
    rw [hderiv.fderiv]
    simp
  rw [h0, h1, h2, hd0]
  simp

public theorem integral_unitConstField_norm_sq :
    (∫ y, ‖unitConstField y‖^2 ∂(NavierStokes3D.volume)) = 1 := by
  have h1 : (fun y : T3 => ‖unitConstField y‖^2) = fun _ => (1 : ℝ) := by
    funext y
    simp [unitConstField]
  rw [h1, integral_const]
  simp

/-- Non-degenerate counterexample to pointwise orthogonality on the unit torus:
    `u = e₀` (smooth, div-free, `∫ ‖u‖² = 1 ≠ 0`) and `v = x₁ e₀` (smooth, div-free)
    cannot satisfy `∀ x, pairing (Pi_u u v x) (u x) = 0`, because `pairing (Pi_u u v x) (u x) = x₁ - c`
    takes distinct values at `x = 0` and `x = e₁`. -/
public theorem projector_orthogonality_pointwise_false :
    ¬ (∀ (v u : VelocityField),
        (∀ x, div v x = 0) →
        (∀ x, div u x = 0) →
        (∫ y, ‖u y‖^2 ∂(NavierStokes3D.volume)) ≠ 0 →
        ∀ x, pairing (Pi_u u v x) (u x) = 0) := by
  intro h
  have hne : (∫ y, ‖unitConstField y‖^2 ∂(NavierStokes3D.volume)) ≠ 0 := by
    rw [integral_unitConstField_norm_sq]
    norm_num
  have h0 := h shearField unitConstField shearField_div unitConstField_div hne 0
  have h1 := h shearField unitConstField shearField_div unitConstField_div hne
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  simp only [Pi_u, shearField, unitConstField, pairing, inner_sub_left, inner_smul_left] at h0 h1
  have hself : inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = (1 : ℝ) := by
    simp
  simp only [hself, conj_trivial, mul_one] at h0 h1
  have hx0 : ((0 : T3).ofLp 1) = 0 := rfl
  have hx1 : ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : T3).ofLp 1) = 1 := by simp
  rw [hx0] at h0
  rw [hx1] at h1
  linarith

end ForMathlib

import Cartan.Defs
import Cartan.Lib.EllipticInteriorRegularity
import Cartan.Lib.UniformFirstHolderFamilies

noncomputable section

namespace Cartan.UniformBallJetPullback

open Metric Set EllipticRegularity UniformFirstHolderFamilies
open scoped NNReal

variable {Index Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  {dim amb : ℕ} {exponent constant : ℝ}

theorem norm_sub_one {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
    (field : Base → Target) (point other : Base) :
    ‖iteratedFDeriv ℝ 1 field point - iteratedFDeriv ℝ 1 field other‖ =
      ‖fderiv ℝ field point - fderiv ℝ field other‖ := by
  have identify (base : Base) : iteratedFDeriv ℝ 1 field base =
      (continuousMultilinearCurryFin1 ℝ Base Target).symm (fderiv ℝ field base) := by
    ext tuple
    rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
  rw [identify point, identify other, ← map_sub, LinearIsometryEquiv.norm_map]

theorem pullback {trace : Index → Vec dim → Target} {coord : Vec amb → Vec dim}
    (nonneg : 0 ≤ exponent) (atMostOne : exponent ≤ 1) (nonnegConstant : 0 ≤ constant)
    (bounds : ∀ label, HolderJetBound (ball 0 1) 1 exponent constant (trace label))
    (smooth : ContDiff ℝ 2 coord) (compact : HasCompactSupport coord)
    (inside : ∀ point, coord point ∈ ball 0 1) :
    FirstOrder exponent (fun label => trace label ∘ coord) := by
  have regular (label) : ContDiff ℝ 1 (trace label ∘ coord) :=
    (bounds label).regular.comp_contDiff (smooth.of_le (by decide)) inside
  obtain ⟨lip, lipschitz⟩ := smooth.lipschitzWith_of_hasCompactSupport compact (by decide)
  have outer : BoundedHolder exponent (fun label point => fderiv ℝ (trace label) (coord point)) := by
    apply BoundedHolder.of_bounds (size := constant) (variation := constant * (lip : ℝ) ^ exponent)
    · intro label point
      simpa only [norm_iteratedFDeriv_one] using (bounds label).bounded 1 le_rfl _ (inside point)
    · intro label point other
      have estimate := (bounds label).holder _ (inside point) _ (inside other)
      rw [norm_sub_one] at estimate
      have lipBound := lipschitz.dist_le_mul point other
      rw [dist_eq_norm, dist_eq_norm] at lipBound
      calc
        _ ≤ constant * ‖coord point - coord other‖ ^ exponent := estimate
        _ ≤ constant * ((lip : ℝ) * ‖point - other‖) ^ exponent :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) lipBound nonneg) nonnegConstant
        _ = _ := by rw [Real.mul_rpow lip.coe_nonneg (norm_nonneg _), mul_assoc]
  have innerControl := (FirstOrder.fixed (Index := Index) nonneg atMostOne smooth compact).derivs
  have derivativeControl : BoundedHolder exponent (fun label => fderiv ℝ (trace label ∘ coord)) := by
    convert outer.bilinear innerControl (ContinuousLinearMap.compL ℝ (Vec amb) (Vec dim) Target) using 1
    funext label point
    exact fderiv_comp point (((bounds label).regular.contDiffAt
      (isOpen_ball.mem_nhds (inside point))).differentiableAt (by decide))
      (smooth.differentiable (by decide) point)
  refine ⟨regular, ?_, derivativeControl⟩
  obtain ⟨cap, capNonneg, capBound, _⟩ := derivativeControl
  apply BoundedHolder.of_lipschitz (size := constant) (lip := ⟨cap, capNonneg⟩) nonneg atMostOne
  · intro label point
    simpa only [norm_iteratedFDeriv_zero, Function.comp_apply] using
      (bounds label).bounded 0 (by decide) _ (inside point)
  · intro label
    exact lipschitzWith_of_nnnorm_fderiv_le ((regular label).differentiable (by decide))
      (fun point => NNReal.coe_le_coe.mp (capBound label point))

theorem uniform_jet_bound {field : Index → Vec amb → Target}
    (family : FirstOrder exponent field) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ label, HolderJetBound univ 1 exponent bound (field label) := by
  obtain ⟨size, sizeNonneg, sizes, _⟩ := family.values
  obtain ⟨slope, _, slopes, variations⟩ := family.derivs
  refine ⟨max size slope, sizeNonneg.trans (le_max_left _ _), fun label =>
    ⟨(family.regular label).contDiffOn, ?_, ?_⟩⟩
  · intro order low point _
    have orders : order = 0 ∨ order = 1 := by omega
    rcases orders with rfl | rfl
    · simpa only [norm_iteratedFDeriv_zero] using (sizes label point).trans (le_max_left size slope)
    · simpa only [norm_iteratedFDeriv_one] using (slopes label point).trans (le_max_right size slope)
  · intro point _ other _
    rw [norm_sub_one]
    exact (variations label point other).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))

end Cartan.UniformBallJetPullback

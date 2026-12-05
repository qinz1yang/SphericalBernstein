import Cartan.Lib.BindingDiagonalTrace
import Cartan.Lib.PolarOrthogonalActions
import Cartan.Lib.PolarSectionCoordinateBlocks
import Cartan.Lib.PolarSectionReordering

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Cartan.BindingWeylPlaneCutoff

open BindingDiagonalTrace Polar

theorem norm_permute (perm : Equiv.Perm (Fin 3)) (point : Vec 2) :
    ‖permute perm point‖ = ‖point‖ := by
  let embed (base : Vec 2) : Vec 4 := !₂[base 0, base 1, 0, 0]
  have norm_embed (base : Vec 2) : ‖embed base‖ = ‖base‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [embed, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  have reordered : reorder (embed point) perm 1 = embed (permute perm point) := by
    apply PiLp.ext
    intro index
    fin_cases index <;> first | rfl | simp [reorder, embed]
  obtain ⟨rotation, orthogonal, action⟩ :=
    sameOrbit_sectionPoint_reorder 1 (embed point) perm 1 (Or.inl rfl)
  simpa only [action, norm_sectionPoint (dim := 1) (by decide), reordered, norm_embed] using
    norm_polar_act rotation orthogonal (sectionPoint 1 (embed point))

theorem globalize {radius : ℝ} (positive : 0 < radius) {field : Vec 2 → ℝ}
    (signed : SignedScalar radius field) :
    ∃ extended : Vec 2 → ℝ, ContDiff ℝ ∞ extended ∧
      (∀ perm point, extended (permute perm point) = extended point) ∧
      (∀ point, extended (-point) = -extended point) ∧
      ∀ point, ‖point‖ < radius / 3 → extended point = field point := by
  let width := radius / 3
  have width_pos : 0 < width := by dsimp [width]; positivity
  let cutoff (size : ℝ) := Real.smoothTransition (((2 * width) ^ 2 - size ^ 2) / (3 * width ^ 2))
  have cutoff_smooth : ContDiff ℝ ∞ (fun point : Vec 2 => cutoff ‖point‖) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have cutoff_zero (size : ℝ) (outside : 2 * width ≤ size) : cutoff size = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ (by positivity) outside 2)) (by positivity)
  have cutoff_one (point : Vec 2) (inside : ‖point‖ < width) : cutoff ‖point‖ = 1 := by
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ (by positivity : 0 < 3 * width ^ 2)).mpr
    nlinarith [pow_le_pow_left₀ (norm_nonneg point) inside.le 2]
  refine ⟨fun point => cutoff ‖point‖ * field point, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_, ?_⟩
  · intro point
    by_cases inside : ‖point‖ < radius
    · exact cutoff_smooth.contDiffAt.mul (signed.1.contDiffAt
        (Metric.isOpen_ball.mem_nhds (by simpa using inside)))
    · have outside : 2 * width < ‖point‖ := by dsimp [width]; linarith
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds outside] with other hother
      rw [cutoff_zero _ (le_of_lt hother), zero_mul]
  · intro perm point
    dsimp only
    rw [norm_permute]
    by_cases inside : ‖point‖ < radius
    · rw [(signed.2 point inside).1 perm]
    · rw [cutoff_zero _ (by dsimp [width]; linarith), zero_mul, zero_mul]
  · intro point
    dsimp only
    rw [norm_neg]
    by_cases inside : ‖point‖ < radius
    · rw [(signed.2 point inside).2, mul_neg]
    · rw [cutoff_zero _ (by dsimp [width]; linarith), zero_mul, zero_mul, neg_zero]
  · intro point inside
    dsimp only
    rw [cutoff_one point inside, one_mul]

end Cartan.BindingWeylPlaneCutoff

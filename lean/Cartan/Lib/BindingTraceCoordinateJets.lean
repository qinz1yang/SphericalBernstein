import Cartan.Lib.RoundSecondDerivativeRules

noncomputable section

open Filter Cartan.Round
open scoped ContDiff Topology

namespace Cartan.BindingTraceCoordinateJets

variable {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]

def slices (chart : Vec 2 → Target) : Field Target := fun beta label => chart !₂[beta, label]

theorem pair_eta (base : Vec 2) : !₂[base 0, base 1] = base := by
  ext slot
  fin_cases slot <;> rfl

theorem slice_first {chart : Vec 2 → Target} {base : Vec 2}
    (smooth : DifferentiableAt ℝ chart base) (idx : Fin 2) :
    derivAxis idx (slices chart) (base 0) (base 1) = first chart base idx := by
  let line (col : Fin 2) (val : ℝ) := base + (val - base col) • axis col
  have lineDer (col : Fin 2) : HasDerivAt (line col) (axis col) (base col) := by
    simpa [line] using ((((hasDerivAt_id (base col)).sub_const (base col)).smul_const (axis col)).const_add base)
  have rule (col : Fin 2) := smooth.hasFDerivAt.comp_hasDerivAt_of_eq (base col) (lineDer col)
    (show base = line col (base col) by simp [line])
  fin_cases idx
  · change deriv (fun val => chart !₂[val, base 1]) (base 0) = _
    have curve : (fun val => chart !₂[val, base 1]) = chart ∘ line 0 := by
      funext val
      apply congrArg chart
      ext slot
      fin_cases slot <;> simp [line, axis]
    rw [curve]
    exact (rule 0).deriv
  · change deriv (fun val => chart !₂[base 0, val]) (base 1) = _
    have curve : (fun val => chart !₂[base 0, val]) = chart ∘ line 1 := by
      funext val
      apply congrArg chart
      ext slot
      fin_cases slot <;> simp [line, axis]
    rw [curve]
    exact (rule 1).deriv

theorem first_diff_two {chart : Vec 2 → Target} {base : Vec 2}
    (smooth : ContDiffAt ℝ 2 chart base) (idx : Fin 2) :
    DifferentiableAt ℝ (fun point => first chart point idx) base :=
  ((smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt_one).clm_apply
    (differentiableAt_const _)

theorem slice_second {chart : Vec 2 → Target} {base : Vec 2}
    (smooth : ContDiffAt ℝ 2 chart base) (row col : Fin 2) :
    derivAxis row (derivAxis col (slices chart)) (base 0) (base 1) = second chart base row col := by
  let partialField (point : Vec 2) := derivAxis col (slices chart) (point 0) (point 1)
  have eqNear : partialField =ᶠ[𝓝 base] fun point => first chart point col := by
    filter_upwards [smooth.eventually (by simp)] with point hp
    exact slice_first (hp.differentiableAt (by norm_num)) col
  have diff := (first_diff_two smooth col).congr_of_eventuallyEq eqNear
  exact (slice_first diff row).trans (PatchJets.first_congr eqNear row)

theorem second_hessian_two {chart : Vec 2 → Target} {base : Vec 2}
    (smooth : ContDiffAt ℝ 2 chart base) (row col : Fin 2) :
    second chart base row col = fderiv ℝ (fderiv ℝ chart) base (axis row) (axis col) := by
  have diff := (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  unfold second first
  rw [fderiv_clm_apply diff (differentiableAt_const _)]
  simp

theorem second_comp_two {chart : Vec 2 → Target} {change : Vec 2 → Vec 2} {base : Vec 2}
    (smooth : ContDiffAt ℝ 2 change base) (outer : ContDiffAt ℝ 2 chart (change base))
    (row col : Fin 2) : second (chart ∘ change) base row col =
      fderiv ℝ chart (change base) (second change base row col) +
      fderiv ℝ (fderiv ℝ chart) (change base) (first change base row) (first change base col) := by
  have nearOuter := smooth.continuousAt.eventually (outer.eventually (by simp))
  have eqNear : (fun point => first (chart ∘ change) point col) =ᶠ[𝓝 base]
      fun point => fderiv ℝ chart (change point) (first change point col) := by
    filter_upwards [smooth.eventually (by simp), nearOuter] with point hi ho
    exact PatchJets.first_comp (hi.differentiableAt (by norm_num)) (ho.differentiableAt (by norm_num)) col
  have grad := (outer.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have rule := ((grad.comp base (smooth.differentiableAt (by norm_num)).hasFDerivAt).clm_apply
    (first_diff_two smooth col).hasFDerivAt).fderiv
  exact (PatchJets.first_congr eqNear row).trans (DFunLike.congr_fun rule (axis row))

end Cartan.BindingTraceCoordinateJets

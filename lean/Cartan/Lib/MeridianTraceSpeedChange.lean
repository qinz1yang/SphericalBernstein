import Cartan.Proof.cartan_binding_oriented_graph_trace_change
import Cartan.Lib.FoldedEndpointMeridianTrace

noncomputable section

open Function Filter
open scoped InnerProductSpace Matrix ContDiff Topology

namespace Cartan.MeridianTraceSpeedChange

open Round BindingTraceCoordinateJets BindingTraceCofactorChange BindingOrientedGraphTrace

private theorem projected_direction (vec velocity : Vec 4) {scale : ℝ} (nz : scale ≠ 0) :
    ⟪velocity, direction (scale • vec)⟫_ℝ • direction (scale • vec) = ⟪velocity, direction vec⟫_ℝ • direction vec := by
  rcases lt_or_gt_of_ne nz with neg | pos
  · have same : direction (scale • vec) = -direction vec := by
      rw [show scale • vec = -((-scale) • vec) by simp]
      rw [show ∀ v : Vec 4, direction (-v) = -direction v by intro v; simp [direction],
        Proof.EquatorNormalExtensionSlopeSq.direction_smul_pos (neg_pos.mpr neg)]
    simp [same]
  · rw [Proof.EquatorNormalExtensionSlopeSq.direction_smul_pos pos]

private theorem normal_slices {chart : Vec 2 → Vec 4} {base : Vec 2} (smooth : ContDiffAt ℝ 2 chart base) :
    compactNormal (slices chart) (base 0) (base 1) = chartNormal chart base := by
  have value : slices chart (base 0) (base 1) = chart base := congrArg chart (pair_eta base)
  simp only [compactNormal, value, slice_first (smooth.differentiableAt (by decide)), chartNormal, raw]

private theorem total_smul (dim : ℕ) (chart : Vec 2 → Vec 4) (base : Vec 2) (normal : Vec 4) (scale : ℝ) :
    totalTrace dim (chart base) (scale • normal) (mean chart base (scale • normal)) =
      scale * totalTrace dim (chart base) normal (mean chart base normal) := by
  have form : secondForm chart base (scale • normal) = scale • secondForm chart base normal := by
    ext row col; simp [secondForm, real_inner_smul_right]
  have gaps (idx : Fin 3) : gap (scale • normal).ofLp idx = scale * gap normal.ofLp idx := by
    fin_cases idx <;> simp [gap, PiLp.smul_apply] <;> ring
  simp only [totalTrace, mean, shape, form, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, gaps,
    Fin.sum_univ_three, PiLp.smul_apply]
  ring

theorem chart_change (dim : ℕ) {source chart : Vec 2 → Vec 4} {change : Vec 2 → Vec 2} {base : Vec 2}
    (agree : source =ᶠ[𝓝 base] chart ∘ change) (smooth : ContDiffAt ℝ 2 change base)
    (outer : ContDiffAt ℝ 2 chart (change base)) (regular : (fderiv ℝ change base).toLinearMap.det ≠ 0) (velocity : Vec 4) :
    ⟪velocity, compactNormal (slices source) (base 0) (base 1)⟫_ℝ * (physicalGeometry dim (slices source) (base 0) (base 1)).trace =
    ⟪velocity, compactNormal (slices chart) ((change base) 0) ((change base) 1)⟫_ℝ *
      (physicalGeometry dim (slices chart) ((change base) 0) ((change base) 1)).trace := by
  let linear := fderiv ℝ chart (change base)
  let matrix := BindingTraceCofactorChange.coordinates (fderiv ℝ change base)
  let hess := fderiv ℝ (fderiv ℝ chart) (change base)
  let original := chartNormal chart (change base)
  let normal := ⟪velocity, original⟫_ℝ • original
  have baseEq := agree.self_of_nhds
  have vel (idx : Fin 2) : first source base idx = linear (first change base idx) :=
    (PatchJets.first_congr agree idx).trans (PatchJets.first_comp (smooth.differentiableAt (by decide)) (outer.differentiableAt (by decide)) idx)
  have projected : ⟪velocity, chartNormal source base⟫_ℝ • chartNormal source base = normal := by
    unfold chartNormal
    rw [show source base = chart (change base) from baseEq, vel, vel]
    have rawEq := raw_change (chart (change base)) linear (fderiv ℝ change base)
    change raw _ (linear (first change base 0)) (linear (first change base 1)) = _ at rawEq
    rw [rawEq, coordinates_det]
    exact projected_direction _ _ regular
  have metricEq : metric source base = matrixᵀ * metric chart (change base) * matrix := by
    refine Eq.trans ?_ (form_matrix_in_frame (first change base) ((innerSL ℝ).bilinearComp linear linear))
    ext row col; change ⟪first source base row, first source base col⟫_ℝ = ⟪linear _, linear _⟫_ℝ
    rw [vel, vel]
  have perp (vec : Vec 2) : ⟪linear vec, normal⟫_ℝ = 0 := by
    change ⟪linear vec, ⟪velocity, original⟫_ℝ • original⟫_ℝ = 0
    rw [real_inner_smul_right, show ⟪linear vec, original⟫_ℝ = 0 from tangent_perp _ _ _, mul_zero]
  let form := ((innerSL ℝ normal).postcomp (Vec 2)).comp hess
  have axisForm : (Matrix.of fun row col : Fin 2 => form (axis row) (axis col)) = secondForm chart (change base) normal := by
    ext row col
    change ⟪normal, hess (axis row) (axis col)⟫_ℝ = ⟪second chart (change base) row col, normal⟫_ℝ
    rw [second_hessian_two outer, real_inner_comm]
  have formEq : secondForm source base normal = matrixᵀ * secondForm chart (change base) normal * matrix := by
    rw [← axisForm]
    refine Eq.trans ?_ (form_matrix_in_frame (first change base) form)
    ext row col
    change ⟪second source base row col, normal⟫_ℝ = ⟪normal, hess _ _⟫_ℝ
    rw [(PatchJets.second_congr agree row col).trans (second_comp_two smooth outer row col), inner_add_left,
      perp, zero_add, real_inner_comm]
  have meanEq : mean source base normal = mean chart (change base) normal := by
    simpa only [mean, shape, metricEq, formEq] using trace_congruence (metric chart (change base))
      (secondForm chart (change base) normal) matrix (isUnit_iff_ne_zero.mpr (by simpa [matrix, coordinates_det] using regular))
  have sourceReg := (outer.comp base smooth).congr_of_eventuallyEq agree
  rw [normal_slices sourceReg, normal_slices outer, trace_slices dim sourceReg, trace_slices dim outer,
    ← total_smul, ← total_smul, projected, meanEq, show source base = _ from baseEq]
  rfl

abbrev Plane := ℝ × ℝ

private def pack (site : Plane) : Vec 2 := !₂[site.1, site.2]

private theorem pack_smooth : ContDiff ℝ ∞ pack := by
  apply contDiff_euclidean.mpr; intro index
  fin_cases index
  · exact contDiff_fst
  · exact contDiff_snd

theorem field_change (dim : ℕ) {source chart : Field (Vec 4)} {change inverse : Plane → Plane} {site : Plane}
    (agree : uncurry source =ᶠ[𝓝 site] uncurry chart ∘ change) (smooth : ContDiffAt ℝ 2 change site)
    (outer : ContDiffAt ℝ 2 (uncurry chart) (change site)) (back : DifferentiableAt ℝ inverse (change site))
    (recover : inverse ∘ change =ᶠ[𝓝 site] id) (velocity : Vec 4) :
    ⟪velocity, compactNormal source site.1 site.2⟫_ℝ * (physicalGeometry dim source site.1 site.2).trace =
      ⟪velocity, compactNormal chart (change site).1 (change site).2⟫_ℝ * (physicalGeometry dim chart (change site).1 (change site).2).trace := by
  let unpack := FoldedEndpointMeridianTrace.planeCoords
  let base := pack site
  let keyed := pack ∘ change ∘ unpack
  let inv := pack ∘ inverse ∘ unpack
  have extract (loc : Plane) : unpack (pack loc) = loc := rfl
  have pack_unpack (vec : Vec 2) : pack (unpack vec) = vec := pair_eta vec
  have smoothKey : ContDiffAt ℝ 2 keyed base := (pack_smooth.of_le (by simp)).contDiffAt.comp _ (smooth.comp base unpack.contDiff.contDiffAt)
  have smoothInv : DifferentiableAt ℝ inv (keyed base) := (pack_smooth.differentiable (by simp) _).comp _ (back.comp (keyed base) (f := unpack) unpack.differentiableAt)
  have ret : inv ∘ keyed =ᶠ[𝓝 base] id := by
    filter_upwards [unpack.continuous.continuousAt.tendsto.eventually (show ∀ᶠ loc in 𝓝 (unpack base), inverse (change loc) = loc from recover)] with vec eqn
    change pack (inverse (change (unpack vec))) = vec
    rw [eqn, pack_unpack]
  have inj : Injective (fderiv ℝ keyed base) := by
    have deriv := ret.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp base smoothInv (smoothKey.differentiableAt (by decide)), fderiv_id] at deriv
    intro left right equal
    have applyAt (vec : Vec 2) := DFunLike.congr_fun deriv vec
    exact (applyAt left).symm.trans ((congrArg (fderiv ℝ inv (keyed base)) equal).trans (applyAt right))
  have nz : (fderiv ℝ keyed base).toLinearMap.det ≠ 0 := by
    intro zero
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp zero) (LinearMap.ker_eq_bot_of_injective inj)
  have sourceEq : (uncurry source ∘ unpack) =ᶠ[𝓝 base] (uncurry chart ∘ unpack) ∘ keyed :=
    agree.comp_tendsto (unpack.continuous.continuousAt : ContinuousAt unpack base)
  exact chart_change dim sourceEq smoothKey (outer.comp (keyed base) (f := unpack) unpack.contDiff.contDiffAt) nz velocity

end Cartan.MeridianTraceSpeedChange

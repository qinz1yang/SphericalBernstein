import Cartan.Spec.cartan_binding_oriented_graph_trace_change
import Cartan.Lib.BindingTraceCoordinateJets
import Cartan.Lib.BindingTraceCofactorChange

noncomputable section

open Filter Cartan.Round Cartan.BindingTraceCoordinateJets Cartan.BindingTraceCofactorChange
open scoped InnerProductSpace Matrix ContDiff Topology

namespace Cartan.BindingOrientedGraphTrace

def chartNormal (chart : Vec 2 → Vec 4) (base : Vec 2) : Vec 4 :=
  direction (raw (chart base) (first chart base 0) (first chart base 1))

def totalTrace (dim : ℕ) (point normal : Vec 4) (meridian : ℝ) : ℝ :=
  meridian + (∑ idx : Fin 3, -(gap normal.ofLp idx / gap point.ofLp idx)) +
    (dim - 1 : ℕ) * (-normal 2 / point 2)

theorem trace_slices (dim : ℕ) {chart : Vec 2 → Vec 4} {base : Vec 2}
    (smooth : ContDiffAt ℝ 2 chart base) :
    (physicalGeometry dim (slices chart) (base 0) (base 1)).trace =
      totalTrace dim (chart base) (chartNormal chart base) (mean chart base (chartNormal chart base)) := by
  have point : slices chart (base 0) (base 1) = chart base := congrArg chart (pair_eta base)
  have vel := slice_first (smooth.differentiableAt (by norm_num))
  have normal : compactNormal (slices chart) (base 0) (base 1) = chartNormal chart base := by
    simp only [compactNormal, point, vel, chartNormal, raw]
  simp only [physicalGeometry, normal, slice_second smooth, vel, point]
  rfl

theorem trace_of_germ (dim : ℕ) {source chart : Vec 2 → Vec 4} {change : Vec 2 → Vec 2} {base : Vec 2}
    (agreement : source =ᶠ[𝓝 base] chart ∘ change) (smooth : ContDiffAt ℝ 2 change base)
    (outer : ContDiffAt ℝ 2 chart (change base))
    (positive : 0 < (fderiv ℝ change base).toLinearMap.det) :
    (physicalGeometry dim (slices source) (base 0) (base 1)).trace =
      (physicalGeometry dim (slices chart) ((change base) 0) ((change base) 1)).trace := by
  let tangent := fderiv ℝ chart (change base)
  let differential := fderiv ℝ change base
  let hess := fderiv ℝ (fderiv ℝ chart) (change base)
  let normal := chartNormal chart (change base)
  let matrix := BindingTraceCofactorChange.coordinates differential
  have posEq : source base = chart (change base) := agreement.self_of_nhds
  have vel (idx : Fin 2) : first source base idx = tangent (first change base idx) :=
    (PatchJets.first_congr agreement idx).trans (PatchJets.first_comp
      (smooth.differentiableAt (by norm_num)) (outer.differentiableAt (by norm_num)) idx)
  have normalEq : chartNormal source base = normal := by
    unfold chartNormal
    rw [posEq, vel, vel]
    exact normal_change (chart (change base)) tangent differential positive
  have metricEq : metric source base = matrixᵀ * metric chart (change base) * matrix := by
    refine Eq.trans ?_ (form_matrix_in_frame (first change base) ((innerSL ℝ).bilinearComp tangent tangent))
    apply Matrix.ext
    intro row col
    change ⟪first source base row, first source base col⟫_ℝ = ⟪tangent _, tangent _⟫_ℝ
    rw [vel, vel]
  have accel (row col : Fin 2) : second source base row col = tangent (second change base row col) +
      hess (first change base row) (first change base col) :=
    (PatchJets.second_congr agreement row col).trans (second_comp_two smooth outer row col)
  have perpendicular (vec : Vec 2) : ⟪tangent vec, normal⟫_ℝ = 0 :=
    tangent_perp (chart (change base)) tangent vec
  let form := ((innerSL ℝ normal).postcomp (Vec 2)).comp hess
  have formAxis : (Matrix.of fun row col : Fin 2 => form (axis row) (axis col)) =
      secondForm chart (change base) normal := by
    ext row col
    change ⟪normal, hess (axis row) (axis col)⟫_ℝ = ⟪second chart (change base) row col, normal⟫_ℝ
    rw [second_hessian_two outer]
    exact real_inner_comm _ _
  have formEq : secondForm source base normal = matrixᵀ * secondForm chart (change base) normal * matrix := by
    rw [← formAxis]
    refine Eq.trans ?_ (form_matrix_in_frame (first change base) form)
    ext row col
    change ⟪second source base row col, normal⟫_ℝ = ⟪normal, hess _ _⟫_ℝ
    rw [accel, inner_add_left, perpendicular, zero_add]
    exact real_inner_comm _ _
  have unitDet : IsUnit matrix.det := isUnit_iff_ne_zero.mpr (by simpa [matrix, coordinates_det] using positive.ne')
  have traceEq : mean source base normal = mean chart (change base) normal := by
    simpa only [mean, shape, metricEq, formEq] using
      trace_congruence (metric chart (change base)) (secondForm chart (change base) normal) matrix unitDet
  rw [trace_slices dim ((outer.comp base smooth).congr_of_eventuallyEq agreement), trace_slices dim outer,
    posEq, normalEq, traceEq]

end Cartan.BindingOrientedGraphTrace

namespace Cartan.Proof

theorem cartan_binding_oriented_graph_trace_change : Cartan.Spec.cartan_binding_oriented_graph_trace_change := by
  intro dim physical height beta label sample
  let source (point : Vec 2) := physical (point 0) (point 1)
  have rule := BindingOrientedGraphTrace.trace_of_germ dim (source := source)
    (chart := BindingDiagonalTrace.graphPoint height) (change := BindingDiagonalTrace.matrixSample physical)
    (base := !₂[beta, label]) sample.agreement sample.change_smooth sample.graph_smooth sample.orientation
  have packed : slices source = physical := rfl
  rw [packed] at rule
  exact rule

end Cartan.Proof

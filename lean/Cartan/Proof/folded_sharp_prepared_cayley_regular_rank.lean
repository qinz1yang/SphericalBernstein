import Cartan.Spec.folded_sharp_prepared_cayley_regular_rank
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Lib.FoldedPrescribedCayleyChart
import Cartan.Lib.FoldedSignedTraceRegularFrame

noncomputable section

open Set Filter Function Matrix Topology
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.Proof

open Folded FoldedCenterPreparation SharpContinuation BindingCayleyColumns

private theorem cayley_chart_contDiffAt {points : Field (Vec 3)} {time label amplitude : ℝ}
    (position : ContDiffAt ℝ ∞ (uncurry points) (time, label))
    (normal : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) (time, label)) :
    ContDiffAt ℝ 3 (tubeChart points) (center time label amplitude) := by
  let site := center time label amplitude
  let ray := fun coord : Coords 6 => parallelSlice points (coord 0) (coord 1) (coord 2)
  have base : ContDiffAt ℝ 3 (fun coord : Coords 6 => (coord 0, coord 1)) site := by fun_prop
  have cosine : ContDiffAt ℝ 3 (fun coord : Coords 6 => Real.cos (coord 2)) site := by fun_prop
  have sine : ContDiffAt ℝ 3 (fun coord : Coords 6 => Real.sin (coord 2)) site := by fun_prop
  have rayDiff : ContDiffAt ℝ 3 ray site :=
    (cosine.smul ((position.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).comp site base)).add
      (sine.smul ((normal.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).comp site base))
  have skewDiff : ContDiffAt ℝ 3 skewOf site := by
    let linear : Coords 6 →ₗ[ℝ] Mat :=
      { toFun := skewOf
        map_add' := by
          intro first second
          ext row col
          fin_cases row <;> fin_cases col <;> simp [skewOf, add_comm]
        map_smul' := by
          intro scalar coord
          ext row col
          fin_cases row <;> fin_cases col <;> simp [skewOf] }
    exact linear.toContinuousLinearMap.contDiff.contDiffAt
  have atZero : skewOf site = 0 := by
    ext row col
    fin_cases row <;> fin_cases col <;> simp [skewOf, site, BindingCayleyColumns.center]
  have rotDiff : ContDiffAt ℝ 3 (fun coord => cayley (skewOf coord)) site := by
    apply (contDiffAt_const.add skewDiff).mul
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    apply ContDiffAt.comp (g := Ring.inverse) (f := fun coord => (1 : Mat) - skewOf coord) site _
      (contDiffAt_const.sub skewDiff)
    simpa only [atZero, sub_zero, Units.val_one] using
      (contDiffAt_ringInverse (𝕜 := ℝ) (n := 3) (1 : Matˣ))
  have diagDiff : ContDiffAt ℝ 3 diagonalOf (ray site) := by
    let linear : Vec 3 →ₗ[ℝ] Mat :=
      { toFun := diagonalOf
        map_add' := by
          intro first second
          ext row col
          fin_cases row <;> fin_cases col <;> simp [diagonalOf, frameMatrix] <;> ring
        map_smul' := by
          intro scalar point
          ext row col
          fin_cases row <;> fin_cases col <;> simp [diagonalOf, frameMatrix] <;> ring }
    exact linear.toContinuousLinearMap.contDiff.contDiffAt
  have trDiff : ContDiffAt ℝ 3 (fun coord => (cayley (skewOf coord))ᵀ) site :=
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp site rotDiff
  have valDiff := (rotDiff.mul (diagDiff.comp site rayDiff)).mul trDiff
  rw [show tubeChart points = _ from funext (chart_observe points)]
  exact observe.contDiff.contDiffAt.comp site
    (valDiff.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp site rayDiff))

theorem folded_sharp_prepared_cayley_regular_rank :
    Cartan.Spec.folded_sharp_prepared_cayley_regular_rank := by
  intro moving dim dimLower param tube
  obtain ⟨cutoff, cutoffPos, getBuffer⟩ := cartan_folded_smoothed_slice_buffer moving dim dimLower tube
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready points time label amplitude labelBound amplitudeBound coord
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band =>
    ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have jets : SixJetClose (fittedRows moving param) rows cutoff := fun band => (ready.1 band).2.2
  have buffer := getBuffer rows caps jets
  have smooth := fun band => (caps band).1
  have inside : label ∈ FoldedSignedTraceRegularFrame.interior := abs_lt.mp labelBound.2
  have valid : label ∈ labels := Ioo_subset_Icc_self inside
  have small : |amplitude| ≤ (1 : ℝ) / 2 ^ 18 := amplitudeBound.le.trans (by norm_num)
  have position : ContDiffAt ℝ ∞ (uncurry points) (time, label) :=
    (FoldedEndpointAngularFrame.log_slice tube smooth buffer time valid).1
  have normal : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) (time, label) :=
    (FoldedEndpointAngularFrame.log_normal tube smooth buffer time valid).1
  refine ⟨cayley_chart_contDiffAt position normal, ?_⟩
  have curve : ContDiffAt ℝ ∞ (points time) label :=
    position.comp label (contDiffAt_const.prodMk contDiffAt_id)
  have unitCurve : ∀ᶠ arg in 𝓝 label, ‖points time arg‖ = 1 := by
    filter_upwards [Ioo_mem_nhds inside.1 inside.2] with arg near
    exact (FoldedEndpointAngularFrame.log_slice tube smooth buffer time (Ioo_subset_Icc_self near)).2
  obtain ⟨lower, lowerPos, stretch⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have stretchLabel := (stretch time label amplitude valid small).1
  have gaps (index : Fin 3) : sliceGap (parallelSlice points time label amplitude) index ≠ 0 :=
    (FoldedSignedTraceRegularFrame.gap_positive buffer time inside small index).ne'
  obtain ⟨labelCol, heightCol, perpendicular, normRay⟩ := FoldedTubeHeightMeridian.meridian_columns
    (height := amplitude) curve unitCurve (FoldedInteriorAngularChart.tangent_nonzero buffer time label valid)
  change (tubeMetric points param (center time label amplitude)).PosDef
  apply FoldedTubeHeightPairing.metric_posDef_of_kernel
  · have dimReal : (8 : ℝ) ≤ (dim : ℝ) := by exact_mod_cast dimLower
    have positive : 0 < param := by
      change 0 < 3 / ((dim : ℝ) - 1)
      exact div_pos (by norm_num) (by linarith)
    change timeRate param time ≠ 0
    unfold timeRate
    positivity
  · exact FoldedTubeCayleyGapColumns.kernel_of_columns labelCol heightCol
      (FoldedTubeCayleyGapColumns.orbit_velocity_eq points time label amplitude) gaps
      (FoldedTubeHeightMeridian.independent_of_perp (norm_pos_iff.mp (lowerPos.trans_le stretchLabel)) perpendicular normRay)

end Cartan.Proof

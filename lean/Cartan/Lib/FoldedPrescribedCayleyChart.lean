import Cartan.Lib.CoreSlabOrbitCoordinates
import Cartan.Lib.FoldedTubeHeightMeridian
import Cartan.Lib.FoldedTubeHeightPairing
import Cartan.Lib.FoldedTubeCayleyGapColumns
import Cartan.Lib.FoldedEndpointAngularFrame

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedPrescribedCayleyChart

open Folded FoldedCenterPreparation BindingCayleyColumns FoldedInteriorAngularChart

theorem cayley_rotation (coord : Coords 6) : cayley (skewOf coord) ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  let plus : Mat := 1 + skewOf coord
  let minus : Mat := 1 - skewOf coord
  have trans : minusᵀ = plus := by
    ext row col
    fin_cases row <;> fin_cases col <;> simp [minus, plus, skewOf]
  have reverse : plusᵀ = minus := by rw [← trans, transpose_transpose]
  have detEq : plus.det = minus.det := by rw [← trans, det_transpose]
  have detPos : 0 < minus.det := by
    have formula : minus.det = 1 + (coord 3)^2 + (coord 4)^2 + (coord 5)^2 := by
      simp [minus, Matrix.det_fin_three, skewOf]; ring
    rw [formula]; positivity
  have minusUnit := isUnit_iff_ne_zero.mpr detPos.ne'
  have plusUnit : IsUnit plus.det := detEq ▸ minusUnit
  have commute : plus * minus = minus * plus := by dsimp [plus, minus]; noncomm_ring
  have invCommute : minus⁻¹ * plus⁻¹ = plus⁻¹ * minus⁻¹ := by
    rw [← Matrix.mul_inv_rev, commute, Matrix.mul_inv_rev]
  change plus * minus⁻¹ ∈ _
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩
  · rw [transpose_mul, transpose_nonsing_inv, trans, reverse]
    calc
      plus * minus⁻¹ * (plus⁻¹ * minus) = plus * (minus⁻¹ * plus⁻¹) * minus := by simp only [mul_assoc]
      _ = 1 := by rw [invCommute, ← mul_assoc, mul_nonsing_inv _ plusUnit, one_mul, nonsing_inv_mul _ minusUnit]
  · rw [det_mul, detEq, mul_comm, det_nonsing_inv_mul_det _ minusUnit]

def rotationAt (coord : Coords 6) : specialOrthogonalGroup (Fin 3) ℝ := ⟨_, cayley_rotation coord⟩

theorem chart_rotated (points : Field (Vec 3)) (coord : Coords 6) :
    tubeChart points coord = CoreSlabOrbitCoordinates.rotate (rotationAt coord)
      (insertMeridian (parallelSlice points (coord 0) (coord 1) (coord 2))) := by
  ext index
  fin_cases index <;> rfl

theorem spatial_diff {points : Field (Vec 3)} {time label angle : ℝ}
    (position : DifferentiableAt ℝ (Function.uncurry points) (time,label))
    (normal : DifferentiableAt ℝ (Function.uncurry (sliceNormal points)) (time,label)) :
    DifferentiableAt ℝ (tubeChart points) (center time label angle) := by
  let site := center time label angle
  let ray := fun coord : Coords 6 => parallelSlice points (coord 0) (coord 1) (coord 2)
  have base : DifferentiableAt ℝ (fun coord : Coords 6 => (coord 0,coord 1)) site := by fun_prop
  have cosine : DifferentiableAt ℝ (fun coord : Coords 6 => Real.cos (coord 2)) site := by fun_prop
  have sine : DifferentiableAt ℝ (fun coord : Coords 6 => Real.sin (coord 2)) site := by fun_prop
  have rayDiff : DifferentiableAt ℝ ray site := (cosine.smul (position.comp site base)).add (sine.smul (normal.comp site base))
  have skewDiff : DifferentiableAt ℝ skewOf site := by
    apply differentiableAt_pi.mpr; intro row; apply differentiableAt_pi.mpr; intro col
    fin_cases row <;> fin_cases col <;> simp [skewOf] <;> fun_prop
  have atZero : skewOf site = 0 := by
    ext row col; fin_cases row <;> fin_cases col <;> simp [skewOf,site,BindingCayleyColumns.center]
  have inverse := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Matˣ)).differentiableAt
  have rotDiff : DifferentiableAt ℝ (fun coord => cayley (skewOf coord)) site := by
    apply ((differentiableAt_const (c := (1 : Mat))).add skewDiff).mul
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    apply DifferentiableAt.comp (g := Ring.inverse) (f := fun coord => (1 : Mat) - skewOf coord) site _
      ((differentiableAt_const (c := (1 : Mat))).sub skewDiff)
    simpa only [atZero,sub_zero,Units.val_one] using inverse
  have diagDiff : DifferentiableAt ℝ diagonalOf (ray site) := by
    apply differentiableAt_pi.mpr; intro row; apply differentiableAt_pi.mpr; intro col
    fin_cases row <;> fin_cases col <;> simp [diagonalOf, frameMatrix] <;> fun_prop
  have trDiff : DifferentiableAt ℝ (fun coord => (cayley (skewOf coord))ᵀ) site :=
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap.differentiableAt.comp site rotDiff
  have valDiff := (rotDiff.mul (diagDiff.comp site rayDiff)).mul trDiff
  rw [show tubeChart points = _ from funext (chart_observe points)]
  exact observe.differentiableAt.comp site (valDiff.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp site rayDiff))

theorem interior_label {label : ℝ} (inside : label ∈ Ioo (0:ℝ) (Real.pi / 6)) :
    label ∈ SharpContinuation.labels := ⟨by linarith [inside.1,Real.pi_pos], inside.2.le⟩

theorem metric_positive {moving : MovingData} {param : ℝ} {rows : BandRows}
    (positive : 0 < param) (tube : BufferedTube moving param)
    (caps : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    (time label angle : ℝ) (inside : label ∈ Ioo 0 (Real.pi / 6)) (small : |angle| ≤ 1 / 2 ^ 18) :
    (tubeMetric (sectionSlice (roundSection moving rows)) param (center time label angle)).PosDef := by
  let points := sectionSlice (roundSection moving rows)
  have valid := interior_label inside
  have joint := slice_smooth moving tube rows caps buffer time label inside
  have curve : ContDiffAt ℝ ∞ (points time) label := joint.comp label (contDiffAt_const.prodMk contDiffAt_id)
  have unitCurve : ∀ᶠ arg in 𝓝 label, ‖points time arg‖ = 1 := by
    filter_upwards [Ioo_mem_nhds inside.1 inside.2] with arg ha using slice_unit moving tube rows buffer time arg ha
  obtain ⟨lower, lowerPos, stretch⟩ := stretch_at_time buffer
  obtain ⟨stretchLabel, stretchGaps⟩ := stretch time label angle valid small
  have gaps (index : Fin 3) : sliceGap (parallelSlice points time label angle) index ≠ 0 :=
    ((mul_pos lowerPos (FoldedBufferedVolumeRatio.source_gap_positive inside index)).trans_le (stretchGaps index)).ne'
  obtain ⟨labelCol, heightCol, perpendicular, normRay⟩ := FoldedTubeHeightMeridian.meridian_columns
    (height := angle) curve unitCurve (tangent_nonzero buffer time label valid)
  apply FoldedTubeHeightPairing.metric_posDef_of_kernel
  · change timeRate param time ≠ 0; unfold timeRate; positivity
  · exact FoldedTubeCayleyGapColumns.kernel_of_columns labelCol heightCol
      (FoldedTubeCayleyGapColumns.orbit_velocity_eq points time label angle) gaps
      (FoldedTubeHeightMeridian.independent_of_perp (norm_pos_iff.mp (lowerPos.trans_le stretchLabel)) perpendicular normRay)

end Cartan.FoldedPrescribedCayleyChart

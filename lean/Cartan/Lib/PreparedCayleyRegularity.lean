import Cartan.Lib.FoldedPrescribedCayleyChart
import Cartan.Lib.FoldedOrbitGapReflection
import Cartan.Lib.FoldedFinePrescribedVolume

noncomputable section

open Set Filter Function Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PreparedCayleyRegularity

open Folded FoldedCenterPreparation BindingCayleyColumns SharpContinuation

def rotateRay (coord : Coords 6) (ray : Vec 3) : Vec 6 :=
  let rot := cayley (skewOf coord)
  observe (rot * diagonalOf ray * rotᵀ, ray 2)

theorem rotateRay_regular {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {order : WithTop ℕ∞} {base : Space} {coord : Space → Coords 6} {ray : Space → Vec 3}
    (cs : ContDiffAt ℝ order coord base) (rs : ContDiffAt ℝ order ray base)
    {time label height : ℝ} (atCenter : coord base = center time label height) :
    ContDiffAt ℝ order (fun arg => rotateRay (coord arg) (ray arg)) base := by
  let skewLinear : Coords 6 →ₗ[ℝ] Mat :=
    { toFun := skewOf
      map_add' := by intro left right; ext row col; fin_cases row <;> fin_cases col <;> simp [skewOf,add_comm]
      map_smul' := by intro value arg; ext row col; fin_cases row <;> fin_cases col <;> simp [skewOf] }
  have skew : ContDiffAt ℝ order (fun arg => skewOf (coord arg)) base :=
    skewLinear.toContinuousLinearMap.contDiff.contDiffAt.comp base cs
  have zeroSkew : skewOf (coord base) = 0 := by
    rw [atCenter]; ext row col; fin_cases row <;> fin_cases col <;> simp [skewOf,BindingCayleyColumns.center]
  have invert : ContDiffAt ℝ order Ring.inverse ((1 : Mat) - skewOf (coord base)) := by
    simpa only [zeroSkew,sub_zero,Units.val_one] using (contDiffAt_ringInverse (𝕜 := ℝ) (n := order) (1 : Matˣ))
  let rot := fun arg => cayley (skewOf (coord arg))
  have rotSmooth : ContDiffAt ℝ order rot base := by
    unfold rot cayley
    simp only [nonsing_inv_eq_ringInverse]
    exact ((contDiffAt_const (c := (1 : Mat))).add skew).mul (invert.comp
      (f := fun arg => (1 : Mat) - skewOf (coord arg)) base (contDiffAt_const.sub skew))
  let diagLinear : Vec 3 →ₗ[ℝ] Mat :=
    { toFun := diagonalOf
      map_add' := by intro left right; ext row col; fin_cases row <;> fin_cases col <;> simp [diagonalOf,frameMatrix] <;> ring
      map_smul' := by intro value arg; ext row col; fin_cases row <;> fin_cases col <;> simp [diagonalOf,frameMatrix] <;> ring }
  have diag : ContDiffAt ℝ order diagonalOf (ray base) := diagLinear.toContinuousLinearMap.contDiff.contDiffAt
  have tr := (transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp base rotSmooth
  exact observe.contDiff.contDiffAt.comp base (((rotSmooth.mul (diag.comp base rs)).mul tr).prodMk ((contDiffAt_piLp 2).mp rs 2))

theorem chart_regular {points : Field (Vec 3)} {time label : ℝ} {order : WithTop ℕ∞}
    (position : ContDiffAt ℝ order (uncurry points) (time,label))
    (normal : ContDiffAt ℝ order (uncurry (sliceNormal points)) (time,label)) (height : ℝ) :
    ContDiffAt ℝ order (Cartan.tubeChart points) (center time label height) := by
  let base := center time label height
  let site := fun coord : Coords 6 => (coord 0,coord 1)
  have project : ContDiffAt ℝ order site base := by unfold site; fun_prop
  have offset : ContDiffAt ℝ order (fun coord : Coords 6 => coord 2) base := by fun_prop
  have regular := rotateRay_regular (coord := id) (base := base) contDiffAt_id
    ((offset.cos.smul (position.comp (f := site) base project)).add
      (offset.sin.smul (normal.comp (f := site) base project))) rfl
  rw [show Cartan.tubeChart points = _ from funext (chart_observe points)]
  exact regular

theorem signed_geometry {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {time label height : ℝ}
    (inside : label ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6)) (small : |height| ≤ 1 / 2 ^ 18) :
    let points := sectionSlice (roundSection moving rows)
    ContDiffAt ℝ ∞ (Cartan.tubeChart points) (center time label height) ∧
      (tubeMetric points param (center time label height)).PosDef := by
  let points := sectionSlice (roundSection moving rows)
  have valid := Ioo_subset_Icc_self inside
  have smoothRows := fun band => (caps band).1
  have ps := (FoldedEndpointAngularFrame.log_slice tube smoothRows buffer time valid).1
  have ns := (FoldedEndpointAngularFrame.log_normal tube smoothRows buffer time valid).1
  refine ⟨chart_regular ps ns height, ?_⟩
  by_cases pos : 0 < label
  · exact FoldedFinePrescribedVolume.buffered_metric buffer positive.le ⟨pos,inside.2⟩ small
  have source (index : Fin 3) : 0 < FoldedSquareTube.sourceGap label index := by
    rcases (le_of_not_gt pos).eq_or_lt with zero | neg
    · rw [zero]; fin_cases index <;> norm_num [FoldedSquareTube.sourceGap,sliceGap,gap]
    · rw [← neg_neg label,FoldedOrbitGapReflection.source_neg]
      exact FoldedBufferedVolumeRatio.source_gap_positive ⟨neg_pos.mpr neg,by linarith [inside.1]⟩ _
  obtain ⟨lower,reserve,stretch⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  obtain ⟨meridian,gaps⟩ := stretch time label height valid small
  have near : ∀ᶠ arg in 𝓝 label, ‖points time arg‖ = 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds inside] with arg ha using
      (FoldedEndpointAngularFrame.log_slice tube smoothRows buffer time (Ioo_subset_Icc_self ha)).2
  have fixed := ps.comp (f := fun arg : ℝ => (time,arg)) label (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨first,second,perp,unit⟩ := FoldedTubeHeightMeridian.meridian_columns (points := points)
    (height := height) fixed near (FoldedEndpointAngularFrame.log_immersed buffer time valid)
  apply FoldedTubeHeightPairing.metric_posDef_of_kernel
  · change timeRate param time ≠ 0; unfold timeRate; positivity
  · exact FoldedTubeCayleyGapColumns.kernel_of_columns first second
      (FoldedTubeCayleyGapColumns.orbit_velocity_eq points time label height)
      (fun index => ((mul_pos reserve (source index)).trans_le (gaps index)).ne')
      (FoldedTubeHeightMeridian.independent_of_perp (norm_pos_iff.mp (reserve.trans_le meridian)) perp unit)

theorem fine_geometry {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) : FineCenters moving dim (fun rows _ =>
      let points := sectionSlice (roundSection moving rows)
      ∀ time label height, label ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6) → |height| ≤ 1 / 2 ^ 18 →
        ContDiffAt ℝ ∞ (Cartan.tubeChart points) (center time label height) ∧
        (tubeMetric points (parameter dim) (center time label height)).PosDef) := by
  obtain ⟨cutoff,positive,stable⟩ := Proof.cartan_folded_smoothed_slice_buffer moving dim dimension tube
  refine ⟨cutoff,positive,?_⟩
  intro rows force ready points time label height inside small
  have caps : SmoothCapRows (fittedRows moving (parameter dim)) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have buffer := stable rows caps fun band => (ready.1 band).2.2
  have dimReal : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  exact signed_geometry (div_pos (by norm_num) (by linarith)) tube caps buffer inside small

end Cartan.PreparedCayleyRegularity

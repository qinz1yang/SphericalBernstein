import Cartan.Lib.FoldedClosedAngularGaps

noncomputable section

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedClosedVolumeRatio

open Folded FoldedCenterPreparation FoldedSignedAxialSlice FoldedSignedParallelCoordinates FoldedClosedAngularGaps
open FoldedCompactChartRecovery FoldedSquareTube FoldedBufferedVolumeRatio FoldedRoundSectionRegularity FoldedMeridianFrenet
open FoldedAngularSpliceAssembly FoldedPhysicalParallelCoordinates

def curvature (points : Field (Vec 3)) (axis label : ℝ) :=
  ⟪derivAxis 1 (derivAxis 1 points) axis label, sliceNormal points axis label⟫_ℝ /
    ‖derivAxis 1 points axis label‖ ^ 2

def meridianStretch (points : Field (Vec 3)) (pos : Parameter) :=
  Real.cos pos.2.2 - curvature points pos.1 pos.2.1 * Real.sin pos.2.2

def closedRatio (data : MovingData) (rows : BandRows) (pos : Parameter) :=
  meridianStretch (signedAngular data rows) pos * ∏ index : Fin 3,
    dividedGap data rows index pos / dividedGap data rows index (pos.1, pos.2.1, 0)

theorem stretch_smooth {points : Field (Vec 3)} {pos : Parameter}
    (smooth : ContDiffAt ℝ ∞ (uncurry points) (pos.1, pos.2.1))
    (unit : ∀ᶠ z in 𝓝 pos.2.1, ‖points pos.1 z‖ = 1) (speed : deriv (points pos.1) pos.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (meridianStretch points) pos := by
  have tan := partial_smooth smooth 1
  have second := partial_smooth tan 1
  have curve := smooth.comp (f := fun z : ℝ => (pos.1, z)) pos.2.1 (contDiffAt_const.prodMk contDiffAt_id)
  have cn := cross_ne_zero unit.self_of_nhds (perp_unit_of_germ (curve.differentiableAt (by simp)) unit) speed
  have ns := normal_joint smooth cn
  have cs : ContDiffAt ℝ ∞ (uncurry (curvature points)) (pos.1, pos.2.1) :=
    (second.inner ℝ ns).div (tan.norm_sq ℝ) (pow_ne_zero 2 (norm_ne_zero_iff.mpr speed))
  let proj := fun arg : Parameter => (arg.1, arg.2.1)
  have hp : ContDiffAt ℝ ∞ proj pos := contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd)
  have ht : ContDiffAt ℝ ∞ (fun arg : Parameter => arg.2.2) pos := contDiffAt_snd.comp _ contDiffAt_snd
  exact ht.cos.sub ((cs.comp (f := proj) pos hp).mul ht.sin)

private theorem stretch_positive_of_speed {points : Field (Vec 3)} (pos : Parameter)
    (joint : ContDiffAt ℝ ∞ (uncurry points) (pos.1, pos.2.1))
    (unit : ∀ᶠ z in 𝓝 pos.2.1, ‖points pos.1 z‖ = 1) (speed : deriv (points pos.1) pos.2.1 ≠ 0)
    (allHeights : ∀ h : ℝ, |h| ≤ 1 / 2 ^ 18 → deriv (fun z => parallelSlice points pos.1 z h) pos.2.1 ≠ 0)
    (hb : |pos.2.2| ≤ 1 / 2 ^ 18) : 0 < meridianStretch points pos := by
  have hs := joint.comp (f := fun z : ℝ => (pos.1, z)) pos.2.1 (contDiffAt_const.prodMk contDiffAt_id)
  change ContDiffAt ℝ ∞ (points pos.1) pos.2.1 at hs
  apply positive_strip (func := fun h => Real.cos h - curvature points pos.1 pos.2.1 * Real.sin h) hb (by fun_prop) (by simp)
  intro height inside zero
  apply allHeights height inside
  change deriv (fun z => Real.cos height • points pos.1 z + Real.sin height • normal (points pos.1) z) pos.2.1 = 0
  rw [parallel_deriv height hs unit speed]
  change (Real.cos height - curvature points pos.1 pos.2.1 * Real.sin height) • _ = 0
  rw [zero, zero_smul]

theorem stretch_positive {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows)) {pos : Parameter}
    (bound : pos.1 ^ 2 < 1) (inLabel : pos.2.1 ∈ labels) (hb : |pos.2.2| ≤ 1 / 2 ^ 18) :
    0 < meridianStretch (signedAngular data rows) pos :=
  stretch_positive_of_speed pos (signedAngular_smooth tube rows cap buffer bound pos.2.1)
    (.of_forall (angular_unit tube rows cap buffer bound)) (speed_signed buffer bound inLabel)
    (fun _ h => stretch_signed buffer bound inLabel h) hb

theorem closedRatio_facts {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows)) {pos : Parameter}
    (bound : pos.1 ^ 2 < 1) (inside : pos.2.1 ∈ Icc (0 : ℝ) wallLabel) (height : |pos.2.2| ≤ 1 / 2 ^ 18) :
    0 < closedRatio data rows pos ∧ ContDiffAt ℝ ∞ (closedRatio data rows) pos := by
  have labels : pos.2.1 ∈ labels := ⟨le_trans (by linarith [Real.pi_pos]) inside.1, inside.2⟩
  have den (index : Fin 3) := dividedGap_positive tube rows cap buffer bound inside (height := 0) (by norm_num) index
  have num (index : Fin 3) := dividedGap_positive tube rows cap buffer bound inside height index
  refine ⟨mul_pos (stretch_positive tube rows cap buffer bound labels height)
    (Finset.prod_pos (fun index _ => div_pos (num index) (den index))), ?_⟩
  have hs := stretch_smooth (signedAngular_smooth tube rows cap buffer bound pos.2.1)
    (.of_forall (angular_unit tube rows cap buffer bound)) (speed_signed buffer bound labels) (pos := pos)
  apply hs.mul
  apply contDiffAt_prod
  intro index _
  have ds := gap_smooth tube rows cap buffer (p := (pos.1, pos.2.1, 0)) bound labels (by norm_num) index
  have proj : ContDiffAt ℝ ∞ (fun arg : Parameter => (arg.1, arg.2.1, (0 : ℝ))) pos := by fun_prop
  exact (gap_smooth tube rows cap buffer bound labels height index).div (ds.comp (f := fun arg : Parameter => (arg.1, arg.2.1, (0 : ℝ))) pos proj) (den index).ne'

private theorem gap_ratio_interior (data : MovingData) (rows : BandRows) (axis label height : ℝ) (index : Fin 3)
    (inside : label < wallLabel) :
    dividedGap data rows index (axis, label, height) / dividedGap data rows index (axis, label, 0) =
    rawGap data rows index (axis, label, height) / rawGap data rows index (axis, label, 0) := by
  by_cases collapsed : index = 2
  · subst index
    rw [dividedGap_interior data rows (p := (axis, label, height)) inside.ne,
      dividedGap_interior data rows (p := (axis, label, 0)) inside.ne]
    simp only
    exact div_div_div_cancel_right₀ (sub_ne_zero.mpr inside.ne') _ _
  · simp only [dividedGap, collapsed, ite_false]

private theorem ratio_decomp (param : ℝ) (sectionMap : Field (Vec 4)) (time label height : ℝ)
    (gaps : ∀ i : Fin 3, sliceGap (sectionSlice sectionMap time label) i ≠ 0) :
    ratio param sectionMap time label height = meridianStretch (sectionSlice sectionMap) (time, label, height) *
      ∏ index : Fin 3, sliceGap (parallelSlice (sectionSlice sectionMap) time label height) index / sliceGap (sectionSlice sectionMap time label) index := by
  rw [ratio, Fin.prod_univ_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro index _
  rw [parallel_gap]
  change Real.cos height - (-sliceGap (sliceNormal (sectionSlice sectionMap) time label) index /
    sliceGap (sectionSlice sectionMap time label) index) * Real.sin height = _
  field_simp [gaps index]
  ring

private theorem meridianStretch_congr {points other : Field (Vec 3)} {time axis : ℝ} (label height : ℝ)
    (same : points time = other axis) : meridianStretch points (time, label, height) = meridianStretch other (axis, label, height) := by
  have applyCurve (field : Field (Vec 3)) (t : ℝ) : meridianStretch field (t, label, height) =
      Real.cos height - ⟪deriv (deriv (field t)) label, normal (field t) label⟫_ℝ / ‖deriv (field t) label‖ ^ 2 * Real.sin height := rfl
  rw [applyCurve, same, applyCurve]

private theorem rawGap_at_zero (data : MovingData) (rows : BandRows) (axis label : ℝ) (i : Fin 3) :
    rawGap data rows i (axis, label, 0) = sliceGap (signedAngular data rows axis label) i := by simp [rawGap, parallelSlice]

set_option maxHeartbeats 1000000 in
theorem closedRatio_eq {data : MovingData} {rows : BandRows} (buffer : SectionBuffer (roundSection data rows))
    (param time label height : ℝ) (inside : label ∈ Ioo (0 : ℝ) wallLabel) :
    closedRatio data rows (timeAxis time, label, height) = ratio param (roundSection data rows) time label height := by
  let axis := timeAxis time
  let sectionMap := roundSection data rows
  have same : sectionSlice sectionMap time = signedAngular data rows axis := by
    rw [FoldedSquareInverse.slice_eq_at_logSquare]
    change _ = sliceAtSquare sectionMap (timeAxis time ^ 2)
    rw [timeAxis_sq]
  have par : parallelSlice (sectionSlice sectionMap) time = parallelSlice (signedAngular data rows) axis := by
    rw [FoldedInteriorAngularChart.parallel_at_logSquare, parallel_at_square, timeAxis_sq]
  have pos (i : Fin 3) : 0 < sliceGap (sectionSlice sectionMap time label) i := by
    obtain ⟨lower, positive, test⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
    have labels : label ∈ labels := ⟨by linarith [Real.pi_pos, inside.1], inside.2.le⟩
    have h := (test time label 0 labels (by norm_num)).2 i
    exact (mul_pos positive (source_gap_positive inside i)).trans_le (by simpa [parallelSlice] using h)
  change _ = ratio param sectionMap time label height
  rw [ratio_decomp param sectionMap time label height (fun i => (pos i).ne')]
  unfold closedRatio
  apply congrArg₂ (fun left right : ℝ => left * right)
  · exact meridianStretch_congr label height same.symm
  · apply Finset.prod_congr rfl
    intro index _
    rw [gap_ratio_interior _ _ _ _ _ _ inside.2, rawGap_at_zero, rawGap]
    rw [same, par]

end Cartan.FoldedClosedVolumeRatio

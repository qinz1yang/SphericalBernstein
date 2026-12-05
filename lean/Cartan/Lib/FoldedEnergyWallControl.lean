import Cartan.Lib.FoldedRadialEnergyCutoff
import Cartan.Lib.SquareParallelWallReflection

noncomputable section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.FoldedEnergyWallControl

open Folded SharpContinuation FoldedCenterPreparation FoldedPrescribedVolumePairing FoldedPreparedLogSection

abbrev edge : ℝ := Real.pi / 6

def angularCoeff (slice : Slice) := slice.drift ^ 2 / (1 + slice.speed ^ 2) + 1 / slice.length ^ 2

theorem angularCoeff_nonneg (slice : Slice) : 0 ≤ angularCoeff slice := by unfold angularCoeff; positivity

private theorem angle_length_pos {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    (time : ℝ) {label : ℝ} (valid : label ∈ labels) : 0 < ‖deriv (sectionSlice sectionMap time) label‖ := by
  obtain ⟨lower, positive, stretches⟩ := buffer.stretches
  have mem := FoldedSlice.targetLevel_mem time
  have stretch := (stretches _ ⟨mem.1.le,mem.2⟩ label valid 0 (by norm_num)).1
  change 0 < ‖deriv (sliceAtSquare sectionMap (FoldedSlice.targetLevel time)) label‖
  simpa only [parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] using positive.trans_le stretch

private theorem seam_height {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ}
    (buffer : SectionBuffer sectionMap) (smooth : ChamberSmooth height)
    (continuous : ContinuousOn (Function.uncurry height) (univ ×ˢ labels))
    (zero : ∀ time, height time 0 = 0) (gate : ClosedJet param sectionMap height)
    {lenBound : ℝ} (length : ∀ site : ℝ × ℝ, site.2 ∈ Ioo 0 edge →
      (measureSlice (sectionSlice sectionMap) param site.1 site.2).length ≤ lenBound)
    (time : ℝ) {label : ℝ} (inside : label ∈ Ioo 0 edge) : |height time label| ≤ lenBound * label := by
  have valid {arg : ℝ} (ha : arg ∈ Icc 0 label) : arg ∈ labels :=
    ⟨by linarith [ha.1, Real.pi_pos], ha.2.trans inside.2.le⟩
  have cont : ContinuousOn (height time) (Icc 0 label) := continuous.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ha => ⟨mem_univ _, valid ha⟩)
  have diff (arg : ℝ) (ha : arg ∈ Ioo 0 label) : DifferentiableAt ℝ (height time) arg := by
    have member : (time,arg) ∈ FoldedGatedEnergyIntegrability.chamber := ⟨mem_univ _,ha.1,ha.2.trans inside.2⟩
    exact (FoldedRadialEnergyCutoff.axis_hasDerivAt (((smooth (time,arg) member).contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds member)).differentiableAt (by simp))).2.differentiableAt
  obtain ⟨arg, member, slope⟩ := exists_deriv_eq_slope (height time) inside.1 cont
    (fun arg member => (diff arg member).differentiableWithinAt)
  let slice := measureSlice (sectionSlice sectionMap) param time arg
  have interior : arg ∈ Ioo 0 edge := ⟨member.1, member.2.trans inside.2⟩
  have lenPos : 0 < slice.length := angle_length_pos buffer time (valid (Ioo_subset_Icc_self member))
  have base := FoldedBufferedEnergyMass.slopeSq_nonneg param sectionMap height time arg
  have size := pow_le_pow_left₀ (Real.sqrt_nonneg _) (gate.2 time arg interior) 2
  rw [Real.sq_sqrt base] at size
  have angleLe : (deriv (height time) arg) ^ 2 / slice.length ^ 2 ≤ (1 / 120000 : ℝ) ^ 2 :=
    (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (show 0 ≤ 1 + slice.speed ^ 2 by positivity))).trans size
  have normLe : |deriv (height time) arg| ≤ slice.length := by
    have squared := (div_le_iff₀ (sq_pos_of_pos lenPos)).mp angleLe
    nlinarith only [sq_abs (deriv (height time) arg), sq_nonneg slice.length, lenPos, squared, abs_nonneg (deriv (height time) arg)]
  rw [zero, sub_zero, sub_zero] at slope
  rw [slope, abs_div, abs_of_pos inside.1] at normLe
  exact ((div_le_iff₀ inside.1).mp normLe).trans (mul_le_mul_of_nonneg_right (length (time,arg) interior) inside.1.le)

private def prefactor (param : ℝ) (points : Field (Vec 3)) (site : ℝ × ℝ) : ℝ :=
  let tangent := derivAxis 1 points site.1 site.2
  let velocity := timeRate param site.1 • derivAxis 0 points site.1 site.2
  let length := ‖tangent‖
  let drift := ⟪velocity,tangent⟫_ℝ / length ^ 2
  timeWeight param site.1 / timeRate param site.1 * 3 * length * 9 * (1 + ‖velocity‖) * (drift ^ 2 + 1 / length ^ 2)

private theorem prefactor_continuous {param : ℝ} (nonneg : 0 ≤ param) {points : Field (Vec 3)} {site : ℝ × ℝ}
    (reg : ContDiffAt ℝ 1 (Function.uncurry points) site) (length : ‖deriv (points site.1) site.2‖ ≠ 0) :
    ContinuousAt (prefactor param points) site := by
  have angle := (CylinderInteriorPartialJets.axis_regular (order := 0) 1 reg).continuousAt
  have rate := ((CylinderTailWeight.rate_continuous param).comp continuous_fst).continuousAt (x := site)
  have velocity := rate.smul ((CylinderInteriorPartialJets.axis_regular (order := 0) 0 reg).continuousAt)
  have weight := ((CylinderTailWeight.weight_continuous nonneg).comp continuous_fst).continuousAt (x := site)
  have drift := (velocity.inner angle).div (angle.norm.pow 2) (pow_ne_zero 2 length)
  exact (((((weight.div rate (zero_lt_one.trans_le (CylinderTailWeight.rate_ge_one nonneg _)).ne').mul continuousAt_const).mul
    angle.norm).mul continuousAt_const).mul (continuousAt_const.add velocity.norm)).mul
    ((drift.pow 2).add (continuousAt_const.div (angle.norm.pow 2) (pow_ne_zero 2 length)))

private theorem coefficient_le {param : ℝ} (nonneg : 0 ≤ param) {sectionMap : Field (Vec 4)}
    (buffer : SectionBuffer sectionMap) {site : ℝ × ℝ} (inside : site.2 ∈ Ioo 0 edge) :
    let points := sectionSlice sectionMap
    mass param sectionMap site * angularCoeff (measureSlice points param site.1 site.2) ≤
      prefactor param points site * sliceGap (points site.1 site.2) 2 := by
  let points := sectionSlice sectionMap
  let slice := measureSlice points param site.1 site.2
  let velocity := timeRate param site.1 • derivAxis 0 points site.1 site.2
  let normal := sliceNormal points site.1 site.2
  have normalLe : ‖normal‖ ≤ 1 := by
    have frame := FoldedVolumeAngularFrame.angular_frame buffer site.1 inside (height := 0) (by norm_num)
    simpa only [FoldedTubeDualCoordinate.heightVelocity, Real.sin_zero, Real.cos_zero, neg_zero,
      zero_smul, one_smul, zero_add] using frame.2.2.1.le
  have pointLe : ‖points site.1 site.2‖ ≤ 1 := by
    let sample := sectionMap (sectionBeta sectionMap site.1 site.2) site.2
    by_cases zero : FoldedSlice.nonaxial sample = 0
    · change ‖direction (FoldedSlice.nonaxial sample)‖ ≤ 1; simp [direction, zero]
    · exact (NormedSpace.norm_normalize zero).le
  let gapAt := sliceGap (points site.1 site.2)
  have gp (index : Fin 3) : 0 ≤ gapAt index := by
    simpa only [parallelSlice, Real.sin_zero, Real.cos_zero, zero_smul, one_smul, add_zero] using
      (FoldedVolumeAngularFrame.positive_gaps buffer site.1 inside (height := 0) (by norm_num) index).le
  have gapLe (index : Fin 3) : gapAt index ≤ 3 := (le_abs_self _).trans
    ((FoldedOrbitGapForms.gap_abs_le _ index).trans (by linarith))
  have gaps : gapAt 0 * gapAt 1 ≤ 9 := by nlinarith only [mul_le_mul (gapLe 0) (gapLe 1) (gp 1) (by norm_num)]
  have speed : |slice.speed| ≤ ‖velocity‖ := (abs_real_inner_le_norm velocity normal).trans
    (mul_le_of_le_one_right (norm_nonneg _) normalLe)
  have ratio : √(1 + slice.speed ^ 2) ≤ 1 + ‖velocity‖ := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [pow_le_pow_left₀ (abs_nonneg _) speed 2, sq_abs slice.speed, norm_nonneg velocity]⟩
  have coeff : angularCoeff slice ≤ slice.drift ^ 2 + 1 / slice.length ^ 2 :=
    add_le_add_left (div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))) _
  have cosine : 0 < Real.cos (3 * site.2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [inside.1, Real.pi_pos], by linarith [show site.2 < Real.pi / 6 from inside.2]⟩
  let base := timeWeight param site.1 / timeRate param site.1 * 3 * slice.length
  have baseNonneg : 0 ≤ base := mul_nonneg (mul_nonneg (div_nonneg (CylinderTailWeight.weight_pos nonneg _).le
    (Real.sqrt_nonneg _)) (by norm_num)) (norm_nonneg _)
  have eqMass : mass param sectionMap site = base * (gapAt 0 * gapAt 1) * gapAt 2 * √(1 + slice.speed ^ 2) := by
    change timeWeight param site.1 / timeRate param site.1 * (3 * Real.cos (3 * site.2)) *
      (slice.length * (∏ index, gapAt index) / Real.cos (3 * site.2)) * _ = _
    rw [Fin.prod_univ_three]; dsimp only [base]; field_simp [cosine.ne']; ring
  dsimp only
  rw [eqMass]
  calc
    _ = base * (gapAt 0 * gapAt 1) * √(1 + slice.speed ^ 2) * angularCoeff slice * gapAt 2 := by ring
    _ ≤ base * 9 * (1 + ‖velocity‖) * (slice.drift ^ 2 + 1 / slice.length ^ 2) * gapAt 2 := by
      gcongr
      all_goals first | exact gp _ | exact angularCoeff_nonneg slice
    _ = _ := rfl

set_option maxHeartbeats 800000 in
theorem wall_cost {moving : MovingData} {param : ℝ} {rows : BandRows} (nonneg : 0 ≤ param)
    (tube : BufferedTube moving param) (cylinder : CylinderBounds moving param)
    (caps : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    {height : Field ℝ} (smooth : ChamberSmooth height) (continuous : ContinuousOn (Function.uncurry height) (univ ×ˢ labels))
    (zero : ∀ time, height time 0 = 0) (gate : ClosedJet param (roundSection moving rows) height) (radius : ℝ) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ site : ℝ × ℝ, site.1 ∈ Icc (-radius) radius → site.2 ∈ Ioo 0 edge →
      let sectionMap := roundSection moving rows
      let weight := mass param sectionMap site * angularCoeff (measureSlice (sectionSlice sectionMap) param site.1 site.2) *
        height site.1 site.2 ^ 2
      weight ≤ bound * site.2 ∧ weight ≤ bound * (edge - site.2) := by
  let sectionMap := roundSection moving rows
  let points := sectionSlice sectionMap
  let window := Icc (-radius) radius ×ˢ Icc (0 : ℝ) edge
  have compact : IsCompact window := isCompact_Icc.prod isCompact_Icc
  have valid {label : ℝ} (h : label ∈ Icc 0 edge) : label ∈ labels := ⟨by linarith [h.1, Real.pi_pos], h.2⟩
  have regular (site : ℝ × ℝ) (member : site ∈ window) := sectionSlice_c1 tube (fun band => (caps band).1) buffer.radial site (valid member.2)
  have prefCont : ContinuousOn (prefactor param points) window := fun site member =>
    (prefactor_continuous nonneg (regular site member) (angle_length_pos buffer site.1 (valid member.2)).ne').continuousWithinAt
  obtain ⟨major, majorAt⟩ := compact.exists_bound_of_continuousOn prefCont
  let focal := fun time label => sliceGap (points time label) 2
  have focalReg (site : ℝ × ℝ) (member : site ∈ window) : ContDiffAt ℝ 1 (Function.uncurry focal) site :=
    ((contDiffAt_piLp 2).mp (regular site member) 0).sub (contDiffAt_const.mul ((contDiffAt_piLp 2).mp (regular site member) 1))
  have derivativeCont : ContinuousOn (Function.uncurry (derivAxis 1 focal)) window := fun site member =>
    (CylinderInteriorPartialJets.axis_regular (order := 0) 1 (focalReg site member)).continuousAt.continuousWithinAt
  obtain ⟨lip, lipBound⟩ := compact.exists_bound_of_continuousOn derivativeCont
  obtain ⟨length, lenPos, bounds⟩ := FoldedPreparedMassControl.center_lengths tube cylinder caps buffer.radial
  let bound := max (|major| * 3 * length) (|major| * |lip|)
  refine ⟨bound, (mul_nonneg (mul_nonneg (abs_nonneg _) (by norm_num)) lenPos).trans (le_max_left ..), ?_⟩
  intro site radial inside
  let slice := measureSlice points param site.1 site.2
  have member : site ∈ window := ⟨radial, Ioo_subset_Icc_self inside⟩
  have focalNonneg : 0 ≤ focal site.1 site.2 := by simpa only [parallelSlice, Real.sin_zero, Real.cos_zero,
    zero_smul, one_smul, add_zero] using (FoldedVolumeAngularFrame.positive_gaps buffer site.1 inside (height := 0) (by norm_num) 2).le
  have upper : mass param sectionMap site * angularCoeff slice ≤ |major| * focal site.1 site.2 :=
    (coefficient_le nonneg buffer inside).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((majorAt site member).trans (le_abs_self _))) focalNonneg)
  have heightOne : |height site.1 site.2| ≤ 1 := (gate.1 site.1 site.2 (valid member.2)).trans (by norm_num)
  have heightSq : height site.1 site.2 ^ 2 ≤ |height site.1 site.2| := by
    simpa only [← sq, sq_abs] using mul_le_of_le_one_right (abs_nonneg (height site.1 site.2)) heightOne
  have fixed : focal site.1 edge = 0 := by
    have gap := SquareParallelWallReflection.wall_gap_zero moving rows (FoldedSlice.targetLevel site.1) edge 0 2 FoldedOrbitGapForms.source_wall
    change sliceGap (sliceAtSquare sectionMap (FoldedSlice.targetLevel site.1) edge) 2 = 0
    simpa only [parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] using gap
  have onStrip {arg : ℝ} (mem : arg ∈ Icc site.2 edge) : (site.1,arg) ∈ window := ⟨radial, inside.1.le.trans mem.1, mem.2⟩
  have fDiff {arg : ℝ} (mem : arg ∈ Icc site.2 edge) :=
    (FoldedRadialEnergyCutoff.axis_hasDerivAt ((focalReg (site.1,arg) (onStrip mem)).differentiableAt one_ne_zero)).2
  obtain ⟨arg, atArg, slope⟩ := exists_deriv_eq_slope (focal site.1) inside.2
    (fun _ h => (fDiff h).continuousAt.continuousWithinAt) (fun _ h => (fDiff (Ioo_subset_Icc_self h)).differentiableAt.differentiableWithinAt)
  have fsmall := (lipBound (site.1,arg) (onStrip (Ioo_subset_Icc_self atArg))).trans (le_abs_self _)
  change |deriv (focal site.1) arg| ≤ |lip| at fsmall
  rw [slope, fixed, zero_sub, abs_div, abs_neg, abs_of_nonneg focalNonneg, abs_of_pos (sub_pos.mpr inside.2)] at fsmall
  have focalLe := (div_le_iff₀ (sub_pos.mpr inside.2)).mp fsmall
  have focalBound : focal site.1 site.2 ≤ 3 := by
    have unit : ‖points site.1 site.2‖ ≤ 1 := by
      let sample := sectionMap (sectionBeta sectionMap site.1 site.2) site.2
      by_cases vanish : FoldedSlice.nonaxial sample = 0
      · change ‖direction (FoldedSlice.nonaxial sample)‖ ≤ 1; simp [direction, vanish]
      · exact (NormedSpace.norm_normalize vanish).le
    exact (le_abs_self _).trans ((FoldedOrbitGapForms.gap_abs_le _ 2).trans (by linarith))
  have seam := seam_height buffer smooth continuous zero gate (fun site h => (bounds site h).1) site.1 inside
  dsimp only
  constructor
  · calc
      _ ≤ (|major| * 3) * (length * site.2) := mul_le_mul
        (upper.trans (mul_le_mul_of_nonneg_left focalBound (abs_nonneg _))) (heightSq.trans seam) (sq_nonneg _) (by positivity)
      _ ≤ bound * site.2 := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left ..) inside.1.le
  · calc
      _ ≤ |major| * (|lip| * (edge - site.2)) := (mul_le_mul_of_nonneg_right upper (sq_nonneg _)).trans
        ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) focalNonneg) (heightSq.trans heightOne)).trans
          (mul_le_mul_of_nonneg_left focalLe (abs_nonneg _)))
      _ ≤ bound * (edge - site.2) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (sub_nonneg.mpr inside.2.le)

end Cartan.FoldedEnergyWallControl

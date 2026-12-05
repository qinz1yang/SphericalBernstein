import Cartan.Spec.angular_energy_bracketing_slices

open Set MeasureTheory Cartan.AngularCylinder

namespace Cartan.Proof

private theorem sliceEnergy_continuousOn {strip : Set ℝ} (compact : IsCompact strip)
    {profile : ℝ × ℝ → ℝ} (regular : ∀ time ∈ strip, ∀ angle ∈ angularChamber,
      ContDiffAt ℝ 1 profile (time, angle)) : ContinuousOn (chamberSliceEnergy profile) strip := by
  let density := fun point : ℝ × ℝ =>
    (fderiv ℝ profile point (0, 1)) ^ 2 * (3 * Real.cos (3 * point.2))
  have atPoint (point : ℝ × ℝ) (hp : point ∈ strip ×ˢ angularChamber) :
      ContinuousAt density point := by
    have derivCont : ContinuousAt (fun pos : ℝ × ℝ => fderiv ℝ profile pos (0, 1)) point :=
      ((regular point.1 hp.1 point.2 hp.2).continuousAt_fderiv (by simp)).clm_apply
        continuousAt_const
    exact (derivCont.pow 2).mul (by fun_prop)
  have onRectangle : ContinuousOn density (strip ×ˢ angularChamber) :=
    fun point hp => (atPoint point hp).continuousWithinAt
  have chamberCompact : IsCompact angularChamber := isCompact_Icc
  have chamberMeas := ae_restrict_mem (μ := volume)
    (show MeasurableSet angularChamber from measurableSet_Icc)
  obtain ⟨bound, boundOn⟩ := (compact.prod chamberCompact).bddAbove_image onRectangle.norm
  change ContinuousOn (fun time : ℝ => ∫ angle in angularChamber, density (time, angle)) strip
  apply continuousOn_of_dominated (bound := fun _ => bound)
  · intro time ht
    have angleCont : ContinuousOn (fun angle => density (time, angle)) angularChamber :=
      fun angle ha => ((atPoint (time, angle) ⟨ht, ha⟩).comp
        (Continuous.prodMk_right time).continuousAt).continuousWithinAt
    exact (angleCont.integrableOn_compact chamberCompact).aestronglyMeasurable
  · intro time ht
    filter_upwards [chamberMeas] with angle ha
    exact boundOn (mem_image_of_mem _ (show (time, angle) ∈ strip ×ˢ angularChamber from ⟨ht, ha⟩))
  · exact integrableOn_const chamberCompact.measure_ne_top
  · filter_upwards [chamberMeas] with angle ha
    intro time ht
    exact ((atPoint (time, angle) ⟨ht, ha⟩).comp (f := fun pos : ℝ => (pos, angle))
      (Continuous.prodMk_left angle).continuousAt).continuousWithinAt

private theorem sliceEnergy_nonneg (profile : ℝ × ℝ → ℝ) (time : ℝ) :
    0 ≤ chamberSliceEnergy profile time := by
  unfold chamberSliceEnergy
  apply setIntegral_nonneg (show MeasurableSet angularChamber from measurableSet_Icc)
  intro angle ha
  apply mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ?_)
  apply Real.cos_nonneg_of_mem_Icc
  change 0 ≤ angle ∧ angle ≤ Real.pi / 6 at ha
  constructor <;> linarith [Real.pi_pos, ha.1, ha.2]

theorem angular_energy_bracketing_slices : Cartan.Spec.angular_energy_bracketing_slices := by
  intro param divisor energy center width profile hdiv _ hwidth compact weightCont floorBound
    window regular energyBound
  let strip := timeStrip param (1 / 3) 12
  let weighted := fun time => radialWeight param time / divisor * chamberSliceEnergy profile time
  have sliceCont := sliceEnergy_continuousOn compact regular
  have integrable : IntegrableOn weighted strip :=
    ((weightCont.div_const divisor).mul sliceCont).integrableOn_compact compact
  have weightNonneg (time : ℝ) (ht : time ∈ strip) : 0 ≤ radialWeight param time / divisor :=
    div_nonneg (le_trans (by norm_num) (floorBound time ht)) hdiv.le
  have nonneg : 0 ≤ᵐ[volume.restrict strip] weighted := by
    filter_upwards [ae_restrict_mem (μ := volume) compact.measurableSet] with time ht
    exact mul_nonneg (weightNonneg time ht) (sliceEnergy_nonneg profile time)
  have half (lo hi : ℝ) (length_eq : hi - lo = width) (subset : Icc lo hi ⊆ strip) :
      ∃ time ∈ Icc lo hi, chamberSliceEnergy profile time ≤
        (2 ^ 18 * divisor / width) * energy ^ 2 := by
    have ordered : lo ≤ hi := by linarith
    obtain ⟨time, ht, minimum⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ordered)
      (sliceCont.mono subset)
    refine ⟨time, ht, ?_⟩
    let lower := (1 / 2 ^ 18 : ℝ) / divisor * chamberSliceEnergy profile time
    have budget : width * lower ≤ energy ^ 2 := calc
      width * lower = ∫ _ in Icc lo hi, lower := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le ordered, length_eq, smul_eq_mul]
      _ ≤ ∫ pos in Icc lo hi, weighted pos := by
        apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
          (integrable.mono_set subset) measurableSet_Icc
        intro pos hp
        exact mul_le_mul (div_le_div_of_nonneg_right (floorBound pos (subset hp)) hdiv.le)
          (isMinOn_iff.mp minimum pos hp) (sliceEnergy_nonneg profile time)
          (weightNonneg pos (subset hp))
      _ ≤ ∫ pos in strip, weighted pos :=
        setIntegral_mono_set integrable nonneg (Filter.Eventually.of_forall fun _ hp => subset hp)
      _ ≤ energy ^ 2 := energyBound
    calc
      chamberSliceEnergy profile time = (2 ^ 18 * divisor / width) * (width * lower) := by
        dsimp only [lower]
        field_simp [hdiv.ne', hwidth.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left budget (by positivity)
  obtain ⟨left, hl, leftBound⟩ := half (center - width) center (by ring)
    (fun _ hp => window ⟨hp.1, hp.2.trans (by linarith)⟩)
  obtain ⟨right, hr, rightBound⟩ := half center (center + width) (by ring)
    (fun _ hp => window ⟨le_trans (by linarith) hp.1, hp.2⟩)
  exact ⟨left, hl, right, hr, leftBound, rightBound⟩

end Cartan.Proof

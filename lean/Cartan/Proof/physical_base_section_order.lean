import Cartan.Spec.physical_base_section_order
import Cartan.Lib.FoldedChamberChordCoordinates
import Cartan.Lib.MovingSplineSpans

noncomputable section

open Set Real

namespace Cartan.Proof

private def turnedAngle (center : PhysicalCenter) (radial label : ℝ) : ℝ :=
  label + arctan (sin (3 * label) * cos (3 * label) *
    turnField center.baseStretch center.turnStretch center.base radial (sin (3 * label) ^ 2))

private theorem continuous_turnedAngle (center : PhysicalCenter) (radial : ℝ) :
    Continuous (turnedAngle center radial) := by
  have chebCont (order : ℕ) : Continuous (cheb order) :=
    (MovingSplineSpans.cheb_smooth order).continuous
  unfold turnedAngle turnField
  fun_prop

private theorem turned_cosine (label twist : ℝ) :
    let wave := sin (3 * label)
    let cosine := cos (3 * label)
    let bend := arctan (wave * cosine * twist)
    cos (3 * (label + bend)) = cos bend ^ 3 * cosine *
      (1 - 3 * wave ^ 2 * twist + wave ^ 2 * (1 - wave ^ 2) * twist ^ 2 * (wave ^ 2 * twist - 3)) := by
  dsimp only
  have cosTriple (arg : ℝ) : cos (3 * arg) = cos arg ^ 3 - 3 * cos arg * sin arg ^ 2 := by
    rw [Real.cos_three_mul]
    linear_combination 3 * cos arg * (Real.sin_sq_add_cos_sq arg)
  have sinTriple (arg : ℝ) : sin (3 * arg) = 3 * sin arg * cos arg ^ 2 - sin arg ^ 3 := by
    rw [Real.sin_three_mul]
    linear_combination -3 * sin arg * (Real.sin_sq_add_cos_sq arg)
  have sinBend (value : ℝ) : sin (arctan value) = value * cos (arctan value) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  rw [mul_add, Real.cos_add, cosTriple (arctan _), sinTriple (arctan _), sinBend,
    show 1 - sin (3 * label) ^ 2 = cos (3 * label) ^ 2 by linarith [Real.sin_sq_add_cos_sq (3 * label)]]
  ring

private theorem maps_angle_interval {angle : ℝ → ℝ} (cont : Continuous angle) (origin : angle 0 = 0)
    (positive : ∀ label ∈ Ioo (-(π / 6)) (π / 6), 0 < cos (3 * angle label)) :
    MapsTo angle (Icc (-(π / 6)) (π / 6)) (Icc (-(π / 6)) (π / 6)) := by
  have zeroMem : (0 : ℝ) ∈ Ioo (-(π / 6)) (π / 6) := ⟨by linarith [Real.pi_pos], by positivity⟩
  have inside : MapsTo angle (Ioo (-(π / 6)) (π / 6)) (Icc (-(π / 6)) (π / 6)) := by
    intro label member
    apply abs_le.mp
    by_contra! beyond
    have crossed : π / 6 ∈ Icc |angle 0| |angle label| := ⟨by rw [origin, abs_zero]; positivity, beyond.le⟩
    obtain ⟨site, hsite, hit⟩ := isPreconnected_Ioo.intermediate_value zeroMem member cont.abs.continuousOn crossed
    change |angle site| = π / 6 at hit
    have cosineZero : cos (3 * angle site) = 0 := by
      rw [← Real.cos_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), hit,
        show 3 * (π / 6) = π / 2 by ring, Real.cos_pi_div_two]
    exact (positive site hsite).ne' cosineZero
  simpa only [closure_Ioo (ne_of_lt (zeroMem.1.trans zeroMem.2)), isClosed_Icc.closure_eq] using
    inside.closure cont

private theorem turnedAngle_mem {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    {radial : ℝ} (radialMem : radial ∈ Icc (0 : ℝ) 1) :
    MapsTo (turnedAngle center radial) (Icc (-(π / 6)) (π / 6)) (Icc (-(π / 6)) (π / 6)) := by
  apply maps_angle_interval (continuous_turnedAngle center radial) (by simp [turnedAngle])
  intro label member
  have cosinePos : 0 < cos (3 * label) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [member.1], by linarith [member.2]⟩
  have waveMem : sin (3 * label) ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have factor := (bounds.2.2.1 radial radialMem _ waveMem).2.1
  rw [turnedAngle, turned_cosine]
  exact mul_pos (mul_pos (pow_pos (Real.cos_arctan_pos _) _) cosinePos) factor

private theorem sorted_rotated_meridian (angle radius axial height scale : ℝ)
    (angleMem : angle ∈ Icc (-(π / 6)) (π / 6)) (radiusNonneg : 0 ≤ radius)
    (axialNonneg : 0 ≤ axial) (scaleNonneg : 0 ≤ scale) :
    let point := rotateSection angle (scale • (!₂[radius, 0, axial, height] : Vec 4))
    FoldedOrbitChordTransfer.Sorted point ∧ 0 ≤ point 2 := by
  dsimp only
  constructor
  · apply FoldedChamberChordCoordinates.sorted_of_gaps
    intro index
    have scaled : FoldedGapSpectralRecovery.planeGap
        (rotateSection angle (scale • (!₂[radius, 0, axial, height] : Vec 4))) index =
        (scale * radius) * FoldedSquareTube.sourceGap angle index := by
      fin_cases index <;> simp [FoldedGapSpectralRecovery.planeGap, FoldedSlice.nonaxial,
        rotateSection, PiLp.smul_apply, FoldedSquareTube.sourceGap, sliceGap, gap] <;> ring
    rw [scaled]
    exact mul_nonneg (mul_nonneg scaleNonneg radiusNonneg) (FoldedBufferSampleRecovery.source_gap_nonneg angleMem index)
  · exact mul_nonneg scaleNonneg axialNonneg

theorem physical_base_section_order : Cartan.Spec.physical_base_section_order := by
  intro dim center bounds site member
  have angleMem := turnedAngle_mem bounds ⟨sq_nonneg (sin site.1), Real.sin_sq_le_one _⟩ member.2
  have radiusNonneg := Real.sin_nonneg_of_nonneg_of_le_pi member.1.1 (by linarith [member.1.2, Real.pi_pos])
  have axialNonneg := Real.cos_nonneg_of_mem_Icc ⟨by linarith [member.1.1, Real.pi_pos], member.1.2⟩
  exact sorted_rotated_meridian _ _ _ _ _ angleMem radiusNonneg axialNonneg (inv_nonneg.mpr (norm_nonneg _))

end Cartan.Proof

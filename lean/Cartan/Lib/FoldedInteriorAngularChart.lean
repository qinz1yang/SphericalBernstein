import Cartan.Lib.FoldedSmoothSquareInverse
import Cartan.Lib.FoldedRoundSectionRegularity
import Cartan.Lib.FoldedSectionNormalization
import Cartan.Lib.FoldedSliceSymmetry

noncomputable section

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedInteriorAngularChart

open Folded FoldedCenterPreparation FoldedSquareInverse FoldedSmoothSquareInverse FoldedRoundSectionRegularity

private theorem label_mem {label : ℝ} (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    label ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6) := ⟨by linarith [Real.pi_pos, inside.1], inside.2⟩

theorem beta_smooth_at (data : MovingData) {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (time label : ℝ) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    ContDiffAt ℝ ∞ (uncurry (sectionBeta (roundSection data rows))) (time, label) := by
  let radial := sourceAt (roundSection data rows) (logSquare time, label)
  have bounds : radial ∈ Ioo (0 : ℝ) 1 := (sourceAt_facts buffer (logSquare_mem time)
    (Ioo_subset_Icc_self (label_mem inside))).1
  apply beta_smooth buffer time (label_mem inside)
  have rootPos := Real.sqrt_pos.mpr bounds.1
  have rootLt : √radial < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using bounds.2)
  have rootSmooth : ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => √arg.2) (label, radial) := contDiffAt_snd.sqrt bounds.1.ne'
  have angle := (Real.contDiffAt_arcsin (n := ∞) (by linarith : √radial ≠ -1) rootLt.ne).comp (label, radial) rootSmooth
  have sineNe : Real.sin (Real.arcsin (√radial)) ≠ 0 := by
    rw [Real.sin_arcsin (by linarith) rootLt.le]
    exact rootPos.ne'
  have sectionSmooth := roundSection_smooth data tube rows (fun band => (cap band).1) _ _ sineNe (Ioo_subset_Icc_self inside)
  exact (((contDiffAt_piLp 2).mp sectionSmooth 2).comp (label, radial) (angle.prodMk contDiffAt_fst)).pow 2

theorem foot_facts (data : MovingData) {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (buffer : SectionBuffer (roundSection data rows)) (time label : ℝ) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    let sectionMap := roundSection data rows
    let beta := sectionBeta sectionMap time label
    let foot := sectionMap beta label
    Real.sin beta ≠ 0 ∧ ‖foot‖ = 1 ∧ FoldedSlice.nonaxial foot ≠ 0 := by
  let sectionMap := roundSection data rows
  let beta := sectionBeta sectionMap time label
  let foot := sectionMap beta label
  obtain ⟨betaBounds, _, square⟩ := sectionBeta_facts buffer time (Ioo_subset_Icc_self (label_mem inside))
  have hsin := Real.sin_pos_of_pos_of_lt_pi betaBounds.1 (lt_trans betaBounds.2 (by linarith [Real.pi_pos]))
  have radial := FoldedSlice.square_mem (Real.sin beta) (Real.neg_one_le_sin _) (Real.sin_le_one _)
  have unit : ‖foot‖ = 1 := FoldedSectionNormalization.roundSection_unit data rows beta label
    (tube.radial label (Ioo_subset_Icc_self inside) _ radial).1
  refine ⟨hsin.ne', unit, ?_⟩
  intro zero
  have z0 : foot 0 = 0 := congrArg (fun vec : Vec 3 => vec 0) zero
  have z1 : foot 1 = 0 := congrArg (fun vec : Vec 3 => vec 1) zero
  have z3 : foot 3 = 0 := congrArg (fun vec : Vec 3 => vec 2) zero
  have total := FoldedSlice.norm4_sq foot
  rw [unit, z0, z1, z3] at total
  have small : foot 2 ^ 2 < 1 := square.trans_lt (logSquare_mem time).2
  linarith

theorem slice_unit (data : MovingData) {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (buffer : SectionBuffer (roundSection data rows)) (time label : ℝ) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    ‖sectionSlice (roundSection data rows) time label‖ = 1 := by
  have nonzero := (foot_facts data tube rows buffer time label inside).2.2
  let foot := roundSection data rows (sectionBeta (roundSection data rows) time label) label
  change ‖‖FoldedSlice.nonaxial foot‖⁻¹ • FoldedSlice.nonaxial foot‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr nonzero)]

private theorem nonaxial_smooth : ContDiff ℝ ∞ FoldedSlice.nonaxial := by
  apply (contDiff_piLp 2).mpr
  intro index
  fin_cases index <;> simp [FoldedSlice.nonaxial] <;> fun_prop

private theorem sectionSlice_composed (sectionMap : Field (Vec 4)) :
    uncurry (sectionSlice sectionMap) = fun arg : ℝ × ℝ => direction (FoldedSlice.nonaxial
      (sectionMap (sectionBeta sectionMap arg.1 arg.2) arg.2)) := rfl

theorem slice_smooth_of_beta {sectionMap : Field (Vec 4)} (time label : ℝ)
    (hb : ContDiffAt ℝ ∞ (uncurry (sectionBeta sectionMap)) (time, label))
    (smooth : ContDiffAt ℝ ∞ (uncurry sectionMap) (sectionBeta sectionMap time label, label))
    (nonzero : FoldedSlice.nonaxial (sectionMap (sectionBeta sectionMap time label) label) ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry (sectionSlice sectionMap)) (time, label) := by
  rw [sectionSlice_composed]
  have hc := smooth.comp (time, label) (hb.prodMk contDiffAt_snd)
  exact direction_smooth (nonaxial_smooth.contDiffAt.comp (time, label) hc) nonzero

theorem slice_smooth (data : MovingData) {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (time label : ℝ) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    ContDiffAt ℝ ∞ (uncurry (sectionSlice (roundSection data rows))) (time, label) := by
  have facts := foot_facts data tube rows buffer time label inside
  exact slice_smooth_of_beta time label (beta_smooth_at data tube rows cap buffer time label inside)
    (roundSection_smooth data tube rows (fun band => (cap band).1) _ label facts.1 (Ioo_subset_Icc_self inside)) facts.2.2

theorem parallel_at_logSquare (sectionMap : Field (Vec 4)) (time : ℝ) :
    parallelSlice (sectionSlice sectionMap) time = parallelSlice (sliceAtSquare sectionMap) (logSquare time) := by
  funext label height
  simp [parallelSlice, sliceNormal, derivAxis, slice_eq_at_logSquare]

theorem stretch_at_time {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) :
    ∃ lower : ℝ, 0 < lower ∧ ∀ time label height : ℝ, label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) →
      |height| ≤ 1 / 2 ^ 18 →
      lower ≤ ‖deriv (fun arg => parallelSlice (sectionSlice sectionMap) time arg height) label‖ ∧
      ∀ index : Fin 3, lower * sliceGap !₂[Real.cos label, Real.sin label, 0] index ≤
        sliceGap (parallelSlice (sectionSlice sectionMap) time label height) index := by
  obtain ⟨lower, positive, estimates⟩ := buffer.stretches
  refine ⟨lower, positive, fun time label height inLabel inHeight => ?_⟩
  rw [parallel_at_logSquare]
  exact estimates (logSquare time) ⟨(logSquare_mem time).1.le, (logSquare_mem time).2⟩ label inLabel height inHeight

theorem tangent_nonzero {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) (time label : ℝ)
    (inside : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) : derivAxis 1 (sectionSlice sectionMap) time label ≠ 0 := by
  obtain ⟨_, positive, estimates⟩ := stretch_at_time buffer
  have nonzero := positive.trans_le (estimates time label 0 inside (by norm_num)).1
  simpa [parallelSlice, derivAxis] using (norm_pos_iff.mp nonzero)

end Cartan.FoldedInteriorAngularChart

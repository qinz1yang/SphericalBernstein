import Cartan.Lib.FoldedSquareTubeStability
import Cartan.Lib.FoldedSliceSymmetry

noncomputable section

namespace Cartan.SquareRadialSelector

open Set Filter Folded FoldedSquareTube FoldedCenterPreparation FoldedSlice
open scoped Topology

def beta (radial : ℝ) := Real.arcsin (Real.sqrt radial)

def level (sectionMap : Field (Vec 4)) (radial label : ℝ) := (sectionMap (beta radial) label 2) ^ 2

def root (sectionMap : Field (Vec 4)) (square label : ℝ) :=
  sInf {radial ∈ Icc (0 : ℝ) 1 | level sectionMap radial label = square}

theorem slice_eq (sectionMap : Field (Vec 4)) (square label : ℝ) :
    sliceAtSquare sectionMap square label = direction (nonaxial (sectionMap (beta (root sectionMap square label)) label)) := rfl

theorem sin_beta_sq {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) :
    Real.sin (beta radial) ^ 2 = radial := by
  have hs := Real.sqrt_le_one.mpr hr.2
  rw [beta, Real.sin_arcsin (by linarith [Real.sqrt_nonneg radial]) hs, Real.sq_sqrt hr.1]

private theorem axial_same (data : MovingData) (rows : BandRows) (angle : ℝ) {label other : ℝ}
    (hs : Real.sin (3*label) = Real.sin (3*other)) :
    roundSection data rows angle label 2 = roundSection data rows angle other 2 := by
  have hc : ‖baseNormal data.base angle label‖ = ‖baseNormal data.base angle other‖ := by
    have h := baseNormal_norm_sq data.base angle label
    rw [hs, ← baseNormal_norm_sq] at h
    nlinarith [norm_nonneg (baseNormal data.base angle label), norm_nonneg (baseNormal data.base angle other)]
  have hb : ‖baseRay data.base angle label‖ = ‖baseRay data.base angle other‖ := by
    have h := baseRay_norm_sq data.base angle label
    rw [hs, ← baseRay_norm_sq] at h
    nlinarith [norm_nonneg (baseRay data.base angle label), norm_nonneg (baseRay data.base angle other)]
  simp only [roundSection, frame_eq, rotateSection, direction, Matrix.cons_val, WithLp.ofLp_toLp,
    PiLp.smul_apply, PiLp.add_apply, baseNormal, baseRay, rayVec, normalVec] at hc hb ⊢
  rw [hc, hb, hs]

def regularLabel (label : ℝ) := Real.arcsin (Real.sin (3 * label)) / 3

theorem regularLabel_mem (label : ℝ) : regularLabel label ∈ labels := by
  constructor <;> dsimp [regularLabel] <;>
    linarith [Real.neg_pi_div_two_le_arcsin (Real.sin (3*label)), Real.arcsin_le_pi_div_two (Real.sin (3*label))]

theorem sin_regularLabel (label : ℝ) : Real.sin (3 * regularLabel label) = Real.sin (3 * label) := by
  rw [show 3 * regularLabel label = Real.arcsin (Real.sin (3 * label)) by unfold regularLabel; ring]
  exact Real.sin_arcsin (Real.neg_one_le_sin _) (Real.sin_le_one _)

theorem level_regularLabel (data : MovingData) (rows : BandRows) (radial label : ℝ) :
    level (roundSection data rows) radial (regularLabel label) = level (roundSection data rows) radial label :=
  congrArg (fun coord : ℝ => coord ^ 2) (axial_same data rows (beta radial) (sin_regularLabel label))

theorem level_data {data : MovingData} {rows : BandRows}
    (desc : RadialDescent (roundSection data rows)) (label : ℝ) :
    let field := level (roundSection data rows)
    field 0 label = 1 ∧ field 1 label = 0 ∧
    ∀ radial ∈ Icc (0 : ℝ) 1, derivWithin (fun arg => field arg label) (Icc 0 1) radial < 0 := by
  have h := desc _ (regularLabel_mem label)
  have eq (arg : ℝ) := axial_same data rows (beta arg) (sin_regularLabel label).symm
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [level, eq, show roundSection data rows (beta 0) (regularLabel label) 2 = 1 from h.1, one_pow]
  · rw [level, eq, show roundSection data rows (beta 1) (regularLabel label) 2 = 0 from h.2.1]; norm_num
  · simp only [level, eq]; exact h.2.2.2

theorem strictAnti {data : MovingData} {rows : BandRows} (desc : RadialDescent (roundSection data rows))
    (label : ℝ) : StrictAntiOn (fun arg => level (roundSection data rows) arg label) (Icc 0 1) := by
  have hd := (level_data desc label).2.2
  refine strictAntiOn_of_deriv_neg (convex_Icc ..)
    (fun arg ha => (differentiableWithinAt_of_derivWithin_ne_zero (hd arg ha).ne).continuousWithinAt) ?_
  intro arg ha
  rw [interior_Icc] at ha
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ha.1 ha.2)]
  exact hd _ ⟨ha.1.le, ha.2.le⟩

theorem root_spec {data : MovingData} {rows : BandRows} (desc : RadialDescent (roundSection data rows))
    {square : ℝ} (hu : square ∈ Icc (0 : ℝ) 1) (label : ℝ) :
    let sectionMap := roundSection data rows
    root sectionMap square label ∈ Icc (0 : ℝ) 1 ∧ level sectionMap (root sectionMap square label) label = square := by
  obtain ⟨atZero, atOne, hd⟩ := level_data desc label
  have hc : ContinuousOn (fun arg => level (roundSection data rows) arg label) (Icc 0 1) :=
    fun arg ha => (differentiableWithinAt_of_derivWithin_ne_zero (hd _ ha).ne).continuousWithinAt
  obtain ⟨radial, hr, he⟩ := intermediate_value_Icc' zero_le_one hc
    (show square ∈ Icc _ _ by simpa only [atOne, atZero] using hu)
  have onlyRoot : {arg ∈ Icc (0 : ℝ) 1 | level (roundSection data rows) arg label = square} = {radial} := by
    ext arg
    exact ⟨fun h => (strictAnti desc label).injOn h.1 hr (h.2.trans he.symm),
      fun h => by obtain rfl : arg = radial := h; exact ⟨hr, he⟩⟩
  dsimp only [root]; rw [onlyRoot, csInf_singleton]; exact ⟨hr, he⟩

theorem eq_root {data : MovingData} {rows : BandRows} (desc : RadialDescent (roundSection data rows))
    {square radial label : ℝ} (hu : square ∈ Icc (0 : ℝ) 1) (hr : radial ∈ Icc (0 : ℝ) 1)
    (he : level (roundSection data rows) radial label = square) : radial = root (roundSection data rows) square label :=
  (strictAnti desc label).injOn hr (root_spec desc hu label).1 (he.trans (root_spec desc hu label).2.symm)

theorem root_interior {data : MovingData} {rows : BandRows} (desc : RadialDescent (roundSection data rows))
    {square : ℝ} (hu : square ∈ Ioo (0 : ℝ) 1) (label : ℝ) : root (roundSection data rows) square label ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hr, he⟩ := root_spec desc (Ioo_subset_Icc_self hu) label
  obtain ⟨hzero, hone, _⟩ := level_data desc label
  constructor
  · refine lt_of_le_of_ne hr.1 fun h => hu.2.ne ?_
    rw [← h, hzero] at he; exact he.symm
  · refine lt_of_le_of_ne hr.2 fun h => hu.1.ne ?_
    rwa [h, hone] at he

end Cartan.SquareRadialSelector

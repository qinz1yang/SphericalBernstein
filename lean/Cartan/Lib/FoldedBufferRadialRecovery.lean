import Cartan.Lib.FoldedSquareSourceGapBounds
import Cartan.Lib.FoldedSliceSymmetry

noncomputable section

namespace Cartan.FoldedBufferRadialRecovery

open Set FoldedCenterPreparation FoldedSquareTube FoldedSlice

abbrev angles := Icc (0 : ℝ) (Real.pi / 2)

def squareAt (sectionMap : Field (Vec 4)) (label radial : ℝ) : ℝ :=
  (sectionMap (Real.arcsin (√radial)) label 2) ^ 2

theorem radius_mem (beta : ℝ) : Real.sin beta ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, by linarith [Real.sin_sq_add_cos_sq beta, sq_nonneg (Real.cos beta)]⟩

theorem beta_of_radius {beta : ℝ} (mem : beta ∈ angles) :
    Real.arcsin (√(Real.sin beta ^ 2)) = beta := by
  obtain ⟨left, right⟩ := mem
  rw [Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi left (by linarith [Real.pi_pos])),
    Real.arcsin_sin (by linarith [Real.pi_pos]) right]

variable {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
include buffer

theorem square_strictAnti {label : ℝ} (valid : label ∈ labels) :
    StrictAntiOn (squareAt sectionMap label) (Icc 0 1) := by
  have neg := (buffer.radial label valid).2.2.2
  apply strictAntiOn_of_deriv_neg (convex_Icc ..)
  · intro radial mem
    exact (differentiableWithinAt_of_derivWithin_ne_zero (neg radial mem).ne).continuousWithinAt
  · intro radial mem
    rw [interior_Icc] at mem
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds mem.1 mem.2)]
    exact neg radial ⟨mem.1.le, mem.2.le⟩

theorem same_beta {first second label : ℝ} (left : first ∈ angles) (right : second ∈ angles)
    (valid : label ∈ labels) (eq : sectionMap first label 2 ^ 2 = sectionMap second label 2 ^ 2) :
    first = second := by
  have same := (square_strictAnti buffer valid).injOn (radius_mem first) (radius_mem second)
    (by simpa only [squareAt, beta_of_radius left, beta_of_radius right] using eq)
  simpa only [beta_of_radius left, beta_of_radius right] using
    congrArg (fun radial : ℝ => Real.arcsin (√radial)) same

theorem axial_ends {label : ℝ} (valid : label ∈ labels) :
    sectionMap 0 label 2 = 1 ∧ sectionMap (Real.pi / 2) label 2 = 0 := by
  have radial := buffer.radial label valid
  exact ⟨by simpa using radial.1, by simpa using radial.2.1⟩

theorem axial_nonneg {beta label : ℝ} (mem : beta ∈ angles) (valid : label ∈ labels) :
    0 ≤ sectionMap beta label 2 := by
  let radial := Real.sin beta ^ 2
  have inRange := radius_mem beta
  have data := buffer.radial label valid
  rw [← beta_of_radius mem]
  change 0 ≤ sectionMap (Real.arcsin (√radial)) label 2
  rcases eq_or_lt_of_le inRange.1 with eq | pos
  · simp [show radial = 0 from eq.symm, (axial_ends buffer valid).1]
  rcases eq_or_lt_of_le inRange.2 with eq | lt
  · simp [show radial = 1 from eq, (axial_ends buffer valid).2]
  exact (data.2.2.1 radial ⟨pos, lt⟩).le

theorem slice_at_sample {beta label : ℝ} (mem : beta ∈ angles) (valid : label ∈ labels) :
    sliceAtSquare sectionMap (sectionMap beta label 2 ^ 2) label =
      direction (nonaxial (sectionMap beta label)) := by
  let radial := Real.sin beta ^ 2
  have value : squareAt sectionMap label radial = sectionMap beta label 2 ^ 2 := by
    simp only [squareAt, radial, beta_of_radius mem]
  have fiber : {arg ∈ Icc (0 : ℝ) 1 | squareAt sectionMap label arg = sectionMap beta label 2 ^ 2}
      = {radial} := by
    ext arg
    exact ⟨fun h => (square_strictAnti buffer valid).injOn h.1 (radius_mem beta) (h.2.trans value.symm),
      fun h => by obtain rfl : arg = radial := h; exact ⟨radius_mem beta, value⟩⟩
  unfold sliceAtSquare
  change direction (nonaxial (sectionMap (Real.arcsin (√(sInf {arg ∈ Icc (0 : ℝ) 1 |
    squareAt sectionMap label arg = sectionMap beta label 2 ^ 2}))) label)) = _
  rw [fiber, csInf_singleton, beta_of_radius mem]

theorem same_label {square first second : ℝ} (inSquare : square ∈ Ico (0 : ℝ) 1)
    (left : first ∈ labels) (right : second ∈ labels)
    (eq : sliceAtSquare sectionMap square first = sliceAtSquare sectionMap square second) :
    first = second := by
  have zeroHeight : (0 : ℝ) ∈ heights := by constructor <;> norm_num
  have same := buffer.injective square inSquare
    (x₁ := (first, 0)) (x₂ := (second, 0)) ⟨left, zeroHeight⟩ ⟨right, zeroHeight⟩
    (by simpa [parallelSlice] using eq)
  exact congrArg Prod.fst same

theorem sample_gap_bound {beta label : ℝ} (mem : beta ∈ angles) (valid : label ∈ labels)
    (small : sectionMap beta label 2 ^ 2 < 1) :
    ∃ lower : ℝ, 0 < lower ∧ ∀ index : Fin 3, lower * sourceGap label index ≤
      sliceGap (direction (nonaxial (sectionMap beta label))) index := by
  obtain ⟨lower, pos, bounds⟩ := buffer.stretches
  refine ⟨lower, pos, ?_⟩
  have bound := (bounds _ ⟨sq_nonneg _, small⟩ label valid 0 (by norm_num)).2
  simpa only [parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
    slice_at_sample buffer mem valid, sourceGap] using bound

end Cartan.FoldedBufferRadialRecovery

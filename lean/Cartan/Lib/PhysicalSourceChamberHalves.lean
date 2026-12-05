import Cartan.Lib.FoldedMatrixAmbientBlocks
import Cartan.Lib.PhysicalGraphSampling
import Cartan.Lib.PhysicalChamberOrbitSigns
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.FoldedGraphSpectrum

noncomputable section

open Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.PhysicalSourceChamberHalves

open FoldedMatrixAmbientBlocks FoldedMatrixCovariants FoldedGraphPresentation FoldedGraphDiagonal

def determinant (dim : ℕ) (point : Vec (dim + 5)) := cubic (sourceMatrix dim point)

def regularFactor (dim : ℕ) (point : Vec (dim + 5)) :=
  ‖sourceAxis dim point‖ ^ 2 * ((‖sourceFive dim point‖ ^ 2) ^ 3 - determinant dim point ^ 2)

def faceEquation (dim : ℕ) (point : Vec (dim + 5)) := regularFactor dim point * determinant dim point

def orient (back : Bool) (value : ℝ) := if back then -value else value

def half (dim : ℕ) (back : Bool) : Set (Sphere (dim + 4)) :=
  {point | regularFactor dim point.val ≠ 0 ∧ 0 < orient back (determinant dim point.val)}

theorem determinant_analytic (dim : ℕ) : ContDiff ℝ ω (determinant dim) := by
  have entry (row col : Fin 3) : ContDiff ℝ ω (fun matrix : Mat => matrix row col) :=
    (Matrix.entryLinearMap ℝ ℝ row col : Mat →ₗ[ℝ] ℝ).toContinuousLinearMap.contDiff
  have polynomial : ContDiff ℝ ω cubic := by
    unfold cubic
    simp only [Matrix.det_fin_three]
    repeat' first | exact entry _ _ | exact contDiff_const | apply ContDiff.add | apply ContDiff.sub |
      apply ContDiff.mul | apply ContDiff.neg
  exact polynomial.comp (sourceMatrix dim).contDiff

theorem regularFactor_analytic (dim : ℕ) : ContDiff ℝ ω (regularFactor dim) :=
  ((contDiff_norm_sq ℝ).comp (sourceAxis dim).contDiff).mul
    ((((contDiff_norm_sq ℝ).comp (sourceFive dim).contDiff).pow 3).sub ((determinant_analytic dim).pow 2))

theorem faceEquation_analytic (dim : ℕ) : ContDiff ℝ ω (faceEquation dim) :=
  (regularFactor_analytic dim).mul (determinant_analytic dim)

theorem half_open (dim : ℕ) (back : Bool) : IsOpen (half dim back) := by
  apply IsOpen.inter (isOpen_ne.preimage ((regularFactor_analytic dim).continuous.comp continuous_subtype_val))
  have cont : Continuous (fun point : Sphere (dim + 4) => determinant dim point.val) :=
    (determinant_analytic dim).continuous.comp continuous_subtype_val
  cases back
  · exact isOpen_lt continuous_const cont
  · exact isOpen_lt continuous_const cont.neg

theorem half_disjoint (dim : ℕ) : Disjoint (half dim false) (half dim true) := by
  apply disjoint_left.mpr
  intro point front back
  exact (not_lt_of_ge front.2.le) (neg_pos.mp back.2)

theorem face_of_neither {dim : ℕ} {point : Sphere (dim + 4)} (front : point ∉ half dim false)
    (back : point ∉ half dim true) : faceEquation dim point.val = 0 := by
  apply mul_eq_zero.mpr
  by_cases regular : regularFactor dim point.val = 0
  · exact Or.inl regular
  · exact Or.inr (le_antisymm (not_lt.mp (fun pos => front ⟨regular, pos⟩))
      (not_lt.mp (fun neg => back ⟨regular, neg_pos.mpr neg⟩)))

theorem values_at_sample {dim : ℕ} {rep : Presentation dim} {point : Sphere (dim + 4)}
    (sample : Presents rep point) :
    determinant dim point.val = Real.sin rep.beta ^ 3 * Real.sin (3 * rep.label) ∧
    regularFactor dim point.val = Real.cos rep.beta ^ 2 * Real.sin rep.beta ^ 6 *
      Real.cos (3 * rep.label) ^ 2 := by
  have sine : 0 ≤ Real.sin rep.beta := Real.sin_nonneg_of_nonneg_of_le_pi rep.beta_mem.1
    (by linarith [rep.beta_mem.2, Real.pi_pos])
  have cosine : 0 ≤ Real.cos rep.beta := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [rep.beta_mem.1, Real.pi_pos], rep.beta_mem.2⟩
  have axisNorm : ‖sourceAxis dim point.val‖ = Real.cos rep.beta := by
    change ‖((split dim 5) point.val).fst‖ = _
    rw [sample.1, norm_smul, rep.axis_unit, Real.norm_eq_abs, abs_of_nonneg cosine, mul_one]
  have matrixNorm : ‖sourceFive dim point.val‖ = Real.sin rep.beta := by
    rw [← frame.norm_map (sourceFive dim point.val)]
    change ‖FoldedOrbitLift.matrixPart point‖ = _
    rw [sample.2, Polar.norm_polar_conjugate, norm_smul, circle_norm, Real.norm_eq_abs,
      abs_of_nonneg sine, mul_one]
  have detEq : determinant dim point.val = Real.sin rep.beta ^ 3 * Real.sin (3 * rep.label) := by
    change cubic (FoldedOrbitLift.matrixPart point).val = _
    rw [sample.2]
    change cubic (spin _ ((Real.sin rep.beta) • (circle rep.label).val)) = _
    rw [cubic_spin]
    change 3 * √6 * (Real.sin rep.beta • (circle rep.label).val).det = _
    rw [Matrix.det_smul, Fintype.card_fin, ← FoldedGraphSpectrum.circle_det]
    ring
  refine ⟨detEq, ?_⟩
  rw [regularFactor, axisNorm, matrixNorm, detEq]
  linear_combination -Real.cos rep.beta ^ 2 * Real.sin rep.beta ^ 6 *
    Real.sin_sq_add_cos_sq (3 * rep.label)

private theorem positive_test {beta label : ℝ} (hb : beta ∈ Icc 0 (Real.pi / 2))
    (hl : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) :
    (Real.cos beta ^ 2 * Real.sin beta ^ 6 * Real.cos (3 * label) ^ 2 ≠ 0 ∧
      0 < Real.sin beta ^ 3 * Real.sin (3 * label)) ↔ interior beta label := by
  constructor
  · rintro ⟨regular, pos⟩
    have nonneg := Real.sin_nonneg_of_nonneg_of_le_pi hb.1 (by linarith [hb.2, Real.pi_pos])
    refine ⟨⟨lt_of_le_of_ne hb.1 ?_, lt_of_le_of_ne hb.2 ?_⟩, ⟨?_, lt_of_le_of_ne hl.2 ?_⟩⟩
    · rintro rfl
      simp at pos
    · rintro rfl
      simp at regular
    · by_contra! neg
      exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg nonneg _)
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hl.1, Real.pi_pos])))
    · rintro rfl
      rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.cos_pi_div_two] at regular
      simp at regular
  · rintro ⟨radial, angular⟩
    have hs := PhysicalChamberOrbitSigns.sin_beta_pos radial
    have hc := PhysicalChamberOrbitSigns.cos_beta_pos radial
    have hangle := Real.cos_pos_of_mem_Ioo (x := 3 * label)
      ⟨by linarith [angular.1, Real.pi_pos], by linarith [angular.2]⟩
    have hsin := Real.sin_pos_of_pos_of_lt_pi (x := 3 * label)
      (by linarith [angular.1]) (by linarith [angular.2, Real.pi_pos])
    exact ⟨by positivity, by positivity⟩

theorem half_iff {dim : ℕ} {rep : Presentation dim} {point : Sphere (dim + 4)}
    (sample : Presents rep point) (back : Bool) :
    point ∈ half dim back ↔ interior rep.beta (orient back rep.label) := by
  obtain ⟨detEq, factorEq⟩ := values_at_sample sample
  unfold half
  simp only [mem_ofPred_eq, factorEq, detEq]
  cases back
  · exact positive_test rep.beta_mem rep.label_mem
  · have bounds : -rep.label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) :=
      ⟨by linarith [rep.label_mem.2], by linarith [rep.label_mem.1]⟩
    simpa [orient, mul_neg, Real.cos_neg, Real.sin_neg] using positive_test rep.beta_mem bounds

theorem exists_off_faces {dim : ℕ} (positive : 0 < dim) :
    ∃ point : Sphere (dim + 4), faceEquation dim point.val ≠ 0 := by
  let rep : Presentation dim := ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩,
    Real.pi / 12, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    EuclideanSpace.single ⟨0, positive⟩ 1, by simp, 1⟩
  obtain ⟨point, sample⟩ := exists_source rep
  have member := (half_iff sample false).mpr (show interior (Real.pi / 4) (Real.pi / 12) from
    ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩)
  exact ⟨point, mul_ne_zero member.1 (ne_of_gt member.2)⟩

def orbitHalf (dim : ℕ) (field : Field (Vec 4)) (back : Bool) : Set (Sphere (dim + 5)) :=
  {point | ∃ beta label, interior beta (orient back label) ∧ point ∈ Folded.meridianOrbit dim (field beta label)}

theorem image_half {dim : ℕ} (positive : 0 < dim) {field : Field (Vec 4)}
    {base : PhysicalTubeTransfer.Parametrization dim}
    (samples : PhysicalTubeTransfer.Samples field (fun point => (base point).val)) (back : Bool) :
    base '' half dim back = orbitHalf dim field back := by
  ext target
  constructor
  · rintro ⟨point, member, rfl⟩
    obtain ⟨rep, present⟩ := exists_presentation positive point
    exact ⟨rep.beta, rep.label, (half_iff present back).mp member, rep.axis, rep.axis_unit, rep.rotation,
      samples _ rep.beta_mem _ rep.label_mem _ _ rep.axis_unit _
        ((PhysicalGraphSampling.presents_iff_sample rep point).mp present)⟩
  · rintro ⟨beta, label, member, axis, unit, rotation, equal⟩
    have bounds : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) := by
      have angle := member.2
      cases back <;> simp only [orient, Bool.false_eq_true, ↓reduceIte, Bool.true_eq] at angle <;>
        constructor <;> linarith [angle.1, angle.2, Real.pi_pos]
    let rep : Presentation dim := ⟨beta, ⟨member.1.1.le, member.1.2.le⟩, label, bounds, axis, unit, rotation⟩
    obtain ⟨point, present⟩ := exists_source rep
    exact ⟨point, (half_iff present back).mpr member, Subtype.ext ((samples beta rep.beta_mem label bounds
      rotation axis unit point ((PhysicalGraphSampling.presents_iff_sample rep point).mp present)).trans equal.symm)⟩

theorem reflect_sample {dim : ℕ} {center : PhysicalCenter} {beta label : ℝ} {point : Sphere (dim + 5)}
    (member : point ∈ Folded.meridianOrbit dim (physicalPoint center beta label)) :
    sigma point ∈ Folded.meridianOrbit dim (physicalPoint center beta (-label)) := by
  obtain ⟨axis, unit, rotation, equal⟩ := member
  obtain ⟨reorder, reflected⟩ := FoldedReflectionBinding.reflected_meridian axis (physicalPoint center beta label)
  refine ⟨axis, unit, rotation * reorder, ?_⟩
  change reflection dim point.val = _
  rw [equal, Polar.reflection_act, reflected, Polar.act_act, one_mul, PhysicalGraphSampling.point_neg]

theorem reflected_half (dim : ℕ) (center : PhysicalCenter) :
    sigma '' orbitHalf dim (physicalPoint center) false = orbitHalf dim (physicalPoint center) true := by
  ext target
  constructor
  · rintro ⟨point, ⟨beta, label, member, sample⟩, rfl⟩
    exact ⟨beta, -label, by simpa [orient] using member, reflect_sample sample⟩
  · rintro ⟨beta, label, member, sample⟩
    exact ⟨sigma target, ⟨beta, -label, member, reflect_sample sample⟩, Polar.sigma_involutive dim target⟩

end Cartan.PhysicalSourceChamberHalves

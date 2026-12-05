import Cartan.Lib.FoldedDoubledRayAtlas
import Cartan.Lib.FoldedSlabSpectralDistance
import Cartan.Lib.PhysicalSlopePolarChords

noncomputable section

open Set
open scoped NNReal

namespace Cartan.FoldedSourceDirectionLabel

open FoldedDoubledRayAtlas FoldedBindingDisk SharpContinuation
open FoldedSlabSpectralDistance CoreSlabOrbitCoordinates

private theorem reference_distance (first second : ℝ) :
    dist (PhysicalChamberOrbitChords.reference (Real.pi / 2, first))
      (PhysicalChamberOrbitChords.reference (Real.pi / 2, second)) =
      dist (sourceSample first) (sourceSample second) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, PhysicalChamberOrbitChords.reference,
    sourceSample, Fin.sum_univ_succ]

private theorem append_zero_distance (first second : Vec 5) :
    dist (append first 0) (append second 0) = dist first second := by
  have subEq : append first 0 - append second 0 = append (first - second) 0 := by
    ext index
    refine Fin.lastCases ?_ (fun slot => ?_) index
    · change (0 : ℝ) - 0 = 0
      simp
    · simp [append]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm, subEq, append_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]

theorem label_dist_le {first second : ℝ} (left : first ∈ labels) (right : second ∈ labels)
    (rotation other : Rotation) :
    dist first second ≤ 2 * dist (sourceDirection rotation first) (sourceDirection other second) := by
  have endMem : Real.pi / 2 ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  have meridian := (PhysicalSlopePolarChords.polar_chord_controls
    (first := (Real.pi / 2, first)) (second := (Real.pi / 2, second))
    ⟨endMem, left⟩ ⟨endMem, right⟩).2
  simp only [Real.sin_pi_div_two, min_self, one_mul, reference_distance] at meridian
  have ordered := ordered_distance (first := sourceSample first) (second := sourceSample second)
    (FoldedBufferSampleRecovery.source_gap_nonneg left)
    (FoldedBufferSampleRecovery.source_gap_nonneg right) rotation other
  change dist _ _ ≤ dist (append (sourceDirection rotation first) 0)
    (append (sourceDirection other second) 0) at ordered
  rw [append_zero_distance] at ordered
  exact meridian.trans (mul_le_mul_of_nonneg_left ordered (by norm_num))

theorem exists_label : ∃ angle : Vec 5 → ℝ, LipschitzWith 2 angle ∧ (∀ vec, angle vec ∈ labels) ∧
    ∀ label ∈ labels, ∀ rotation : Rotation, angle (sourceDirection rotation label) = label := by
  classical
  let represented : Set (Vec 5) := {vec | ∃ label ∈ labels, ∃ rotation, vec = sourceDirection rotation label}
  let read : Vec 5 → ℝ := fun vec => if member : vec ∈ represented then member.choose else 0
  have witness {vec : Vec 5} (member : vec ∈ represented) :
      read vec ∈ labels ∧ ∃ rotation, vec = sourceDirection rotation (read vec) := by
    simpa only [read, dite_eq_left member] using member.choose_spec
  have lip : LipschitzOnWith 2 read represented := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro first hf second hs
    obtain ⟨valid, rot, eq⟩ := witness hf
    obtain ⟨next, other, otherEq⟩ := witness hs
    simpa only [← eq, ← otherEq, NNReal.coe_ofNat] using label_dist_le valid next rot other
  obtain ⟨extended, extendLip, agree⟩ := lip.extend_real
  let edge := Real.pi / 6
  refine ⟨fun vec => min edge (max (-edge) (extended vec)),
    (extendLip.const_max (-edge)).const_min edge, ?_, ?_⟩
  · intro vec
    exact ⟨le_min (by dsimp [edge]; linarith [Real.pi_pos]) (le_max_left ..), min_le_left ..⟩
  · intro label valid rotation
    let vec := sourceDirection rotation label
    have member : vec ∈ represented := ⟨label, valid, rotation, rfl⟩
    obtain ⟨inRange, other, otherEq⟩ := witness member
    have compare := label_dist_le inRange valid other rotation
    rw [← otherEq, show sourceDirection rotation label = vec from rfl, dist_self, mul_zero] at compare
    have same := dist_le_zero.mp compare
    change min edge (max (-edge) (extended vec)) = label
    rw [← agree member, same, max_eq_right valid.1, min_eq_right valid.2]

end Cartan.FoldedSourceDirectionLabel

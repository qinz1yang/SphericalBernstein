import Cartan.Lib.FoldedCubicMatrixRay
import Cartan.Lib.FoldedDoubledRayAtlas

noncomputable section

open Set Real
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.DoubledRayMatrixEvaluation

open FoldedCubicMeridianFrame FoldedCubicMatrixRay FoldedMatrixCovariants FoldedDoubledRayAtlas

abbrev Site := ℝ × Vec 5 × ℝ

def evaluate (center normal : Plane → Vec 3) (pos : Site) : Vec 6 :=
  let unit := matrix pos.2.1
  let site := (pos.1, cubic unit)
  ambient (unit, cos pos.2.2 • center site + sin pos.2.2 • normal site)

theorem evaluate_smooth {center normal : Plane → Vec 3} (cs : ContDiffOn ℝ ∞ center strip)
    (ns : ContDiffOn ℝ ∞ normal strip) : ContDiffOn ℝ ∞ (evaluate center normal) {pos | pos.2.1 ≠ 0} := by
  let region : Set Site := {pos | pos.2.1 ≠ 0}
  let unit := fun pos : Site => matrix pos.2.1
  let site := fun pos : Site => (pos.1, cubic (unit pos))
  have us : ContDiffOn ℝ ∞ unit region := fun pos member =>
    ((matrix_smooth member).comp pos (contDiffAt_fst.comp pos contDiffAt_snd)).contDiffWithinAt
  have ss : ContDiffOn ℝ ∞ site region := contDiffOn_fst.prodMk (FoldedMatrixAmbientBlocks.smooth_cubic.comp_contDiffOn us)
  have maps : MapsTo site region strip := fun _ member => ⟨trivial, invariant_mem member⟩
  have angle : ContDiffOn ℝ ∞ (fun pos : Site => pos.2.2) region := (contDiff_snd.comp contDiff_snd).contDiffOn
  exact ambient_smooth.comp_contDiffOn (us.prodMk ((angle.cos.smul (cs.comp ss maps)).add (angle.sin.smul (ns.comp ss maps))))

theorem evaluate_at (center normal : Plane → Vec 3) (time label amp : ℝ) (rotation : Rotation) :
    evaluate center normal (time, sourceDirection rotation label, amp) =
      BindingLevelRayDifferential.meridianEmbedding rotation
        (cos amp • place label (center (time, phase label)) + sin amp • place label (normal (time, phase label))) := by
  have unit : matrix (sourceDirection rotation label) = spin rotation (diagonal (cos label) (sin label)) := by
    simpa only [one_smul, sourceDirection, FoldedSlabRayCoordinates.matrixDirection] using
      scaled_matrix label rotation (scale := 1) zero_lt_one
  simp only [evaluate, unit, cubic_spin, cubic_diagonal, ambient_at_ray, place_add, place_smul, phase]

def symmetrize (ray : RayMap) (pos : Site) : Vec 6 :=
  (2 : ℝ)⁻¹ • (ray pos + ray (-pos.1, pos.2))

theorem symmetrize_smooth {ray : RayMap} (smooth : ContDiffOn ℝ ∞ ray {pos | pos.2.1 ≠ 0}) :
    ContDiffOn ℝ ∞ (symmetrize ray) {pos | pos.2.1 ≠ 0} := by
  let reflect := fun pos : Site => (-pos.1, pos.2)
  have rs : ContDiff ℝ ∞ reflect := contDiff_fst.neg.prodMk contDiff_snd
  exact (smooth.add (smooth.comp rs.contDiffOn (fun _ member => member))).const_smul _

theorem symmetrize_even (ray : RayMap) (time : ℝ) (vec : Vec 5) (amp : ℝ) :
    symmetrize ray (-time, vec, amp) = symmetrize ray (time, vec, amp) := by simp [symmetrize, add_comm]

theorem symmetrize_value {ray : RayMap} {time amp : ℝ} {vec : Vec 5} {value : Vec 6}
    (first : ray (time, vec, amp) = value) (second : ray (-time, vec, amp) = value) :
    symmetrize ray (time, vec, amp) = value := by
  change (2 : ℝ)⁻¹ • (ray (time, vec, amp) + ray (-time, vec, amp)) = value
  rw [first, second, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

end Cartan.DoubledRayMatrixEvaluation

import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.PolarOrthogonalActions
import Cartan.Lib.CartanOrbitBlocks
import Cartan.Proof.cartan_smooth_wall_even_extension

noncomputable section

open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace Cartan.FoldedSignedMeridianExtension

open Folded FoldedCenterPreparation Polar

def reflectSample (sample : Vec 4) : Vec 4 := !₂[-sample 0, -sample 1, sample 2, -sample 3]

theorem reflection_meridianPoint {dim : ℕ} (axis : Vec dim) (sample : Vec 4) :
    reflection dim (meridianPoint axis sample) = meridianPoint axis (reflectSample sample) := by
  apply (coordinates dim).injective
  rw [coordinates_reflection]
  simp only [meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change -frame _ = frame _
      rw [← map_neg]
      apply congrArg frame
      ext index
      fin_cases index <;> simp [reflectSample]
    · rfl

theorem meridianPoint_sameOrbit {dim : ℕ} (hdim : 1 ≤ dim) (axis : Vec dim) (unitAxis : ‖axis‖ = 1)
    (sample : Vec 4) : SameOrbit dim (meridianPoint axis sample) (sectionPoint dim sample) := by
  obtain ⟨orthogonal, hax⟩ := exists_axial_orthogonal (sample 2 • axis) (axialRay dim (sample 2))
    (by rw [norm_smul, unitAxis, mul_one, Real.norm_eq_abs, norm_axialRay hdim])
  refine ⟨1, orthogonal, (act_eq_section_iff _ _ _ _).mpr ?_⟩
  simp only [meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨hax, ?_, rfl⟩
  change (1 : Mat) * (frame !₂[sample 0, sample 1, 0, 0, 0]).val * (1 : Mat)ᵀ = _
  simpa only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using section_frame_diagonal sample

theorem extend_signed_part {dim : ℕ} (hdim : 1 ≤ dim) (restricted : Vec 4 → ℝ)
    (smooth : ContDiff ℝ ∞ restricted) (walls : WallSymmetries restricted) :
    ∃ force, SignedForce dim force ∧ ∀ axis : Vec dim, ‖axis‖ = 1 →
      ∀ sample, force (meridianPoint axis sample) = (restricted sample - restricted (reflectSample sample)) / 2 := by
  obtain ⟨field, regular, invariantField, restricts⟩ :=
    Proof.cartan_smooth_wall_even_extension dim hdim restricted ⟨smooth, walls⟩
  have value (axis : Vec dim) (unitAxis : ‖axis‖ = 1) (sample : Vec 4) :
      field (meridianPoint axis sample) = restricted sample := by
    obtain ⟨rotation, orthogonal, same⟩ := meridianPoint_sameOrbit hdim axis unitAxis sample
    rw [← invariantField rotation orthogonal, same, restricts]
  let force := fun point => (field point - field (reflection dim point)) / 2
  refine ⟨force, ⟨(regular.sub (regular.comp (reflection dim).contDiff)).div_const 2, ?_, ?_⟩, ?_⟩
  · intro rotation orthogonal point
    simp only [force, reflection_act, invariantField]
  · intro point
    have twice : reflection dim (reflection dim point) = point := by
      apply (coordinates dim).injective
      simp only [coordinates_reflection]
      change WithLp.toLp 2 ((coordinates dim point).fst, - -(coordinates dim point).snd) = _
      rw [neg_neg]
      rfl
    dsimp only [force]
    rw [twice]
    ring
  · intro axis unitAxis sample
    simp only [force, reflection_meridianPoint, value axis unitAxis]

theorem extend_signed {dim : ℕ} (hdim : 1 ≤ dim) (restricted : Vec 4 → ℝ)
    (smooth : ContDiff ℝ ∞ restricted) (walls : WallSymmetries restricted)
    (odd : ∀ sample, restricted (reflectSample sample) = -restricted sample) :
    ∃ force, SignedForce dim force ∧ ∀ axis : Vec dim, ‖axis‖ = 1 →
      ∀ sample, force (meridianPoint axis sample) = restricted sample := by
  obtain ⟨force, signed, values⟩ := extend_signed_part hdim restricted smooth walls
  exact ⟨force, signed, fun axis unitAxis sample => by rw [values axis unitAxis, odd]; ring⟩

end Cartan.FoldedSignedMeridianExtension

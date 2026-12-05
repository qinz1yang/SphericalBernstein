import Cartan.Lib.BindingDiagonalTrace
import Cartan.Lib.FoldedOrbitSymmetries
import Cartan.Lib.PhysicalSectionRealization
import Cartan.Lib.PolarSignedReflectionOrbit
import Cartan.Lib.RoundReflectionNormalSign
import Cartan.Proof.cartan_smooth_wall_even_extension

noncomputable section

open scoped ContDiff

namespace Cartan.BindingSignedSectionLift

open BindingDiagonalTrace Folded FoldedCenterPreparation FoldedOrbitSymmetries
open PhysicalSectionRealization Polar

theorem exists_signed_force {dim : ℕ} (dimension : 1 ≤ dim) {field : Vec 2 → ℝ}
    (smooth : ContDiff ℝ ∞ field) (walls : ∀ perm point, field (permute perm point) = field point)
    (odd : ∀ point, field (-point) = -field point) :
    ∃ core : Vec (dim + 6) → ℝ, SignedForce dim core ∧
      ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ sample, core (meridianPoint axis sample) = field (planePart sample) := by
  let restricted (sample : Vec 4) := field (planePart sample)
  have smooth_projection : ContDiff ℝ ∞ planePart := by
    apply contDiff_euclidean.mpr
    intro index
    fin_cases index <;> simp [planePart] <;> fun_prop
  have wall_symmetries : WallSymmetries restricted := by
    intro sample perm sign hsign
    exact walls perm (planePart sample)
  obtain ⟨lifted, lift_smooth, invariant, trace⟩ := Proof.cartan_smooth_wall_even_extension
    dim dimension restricted ⟨smooth.comp smooth_projection, wall_symmetries⟩
  have reflected (sample : Vec 4) : lifted (reflection dim (sectionPoint dim sample)) = -restricted sample := by
    obtain ⟨rotation, orthogonal, action⟩ := sameOrbit_reflection
      (point := sectionPoint dim sample) (coord := sample) ⟨1, 1, act_identity _⟩
    rw [← invariant rotation orthogonal (reflection dim (sectionPoint dim sample)), action, trace]
    have plane_eq : planePart (signedReflection sample) = -permute (Equiv.swap 0 2) (planePart sample) := by
      apply PiLp.ext
      intro index
      fin_cases index <;> rfl
    change field (planePart (signedReflection sample)) = -field (planePart sample)
    rw [plane_eq, odd, walls]
  let core (point : Vec (dim + 6)) := (lifted point - lifted (reflection dim point)) / 2
  have signed : SignedForce dim core := by
    refine ⟨(lift_smooth.sub (lift_smooth.comp (reflection dim).toContinuousLinearMap.contDiff)).div_const 2,
      ?_, ?_⟩
    · intro rotation orthogonal point
      dsimp only [core]
      rw [reflection_act, invariant, invariant]
    · intro point
      dsimp only [core]
      rw [RoundReflectionNormalSign.vector_involutive dim point]
      ring
  have agrees (sample : Vec 4) : core (sectionPoint dim sample) = restricted sample := by
    dsimp only [core]
    rw [reflected, trace]
    ring
  let : NeZero dim := ⟨by omega⟩
  refine ⟨core, signed, ?_⟩
  intro axis unit sample
  obtain ⟨orthogonal, axis_eq⟩ := exists_axial_orthogonal axis (sectionAxis dim)
    (unit.trans (sectionAxis_unit dim).symm)
  have action := act_meridian 1 orthogonal axis sample
  rw [axis_eq, act_identity, meridian_eq_section] at action
  exact (signed.2.1 1 orthogonal _).symm.trans ((congrArg core action).trans (agrees sample))

end Cartan.BindingSignedSectionLift

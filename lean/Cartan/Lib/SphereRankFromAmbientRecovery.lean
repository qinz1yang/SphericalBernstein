import Cartan.Defs

noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace Cartan.SphereRankFromAmbientRecovery

private instance dimensionFact (dim : ℕ) : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) := ⟨by simp⟩

theorem injective_mfderiv {source target : ℕ} {lift : Sphere source → Sphere target}
    {recover : Vec (target + 1) → Vec (source + 1)}
    (identity : ∀ point, recover (lift point).val = point.val) (point : Sphere source)
    (smooth : ContMDiffAt (𝓡 source) (𝓡 target) ∞ lift point)
    (regular : ContDiffAt ℝ ∞ recover (lift point).val) :
    Function.Injective (mfderiv (𝓡 source) (𝓡 target) lift point) := by
  let back : Sphere target → Vec (source + 1) := recover ∘ Subtype.val
  have backDiff : MDifferentiableAt (𝓡 target) 𝓘(ℝ, Vec (source + 1)) back (lift point) :=
    (regular.comp_contMDiffAt (contMDiff_coe_sphere (lift point))).mdifferentiableAt (by simp)
  have composed : back ∘ lift = (Subtype.val : Sphere source → Vec (source + 1)) := funext identity
  have rank : Function.Injective (mfderiv (𝓡 source) 𝓘(ℝ, Vec (source + 1))
      (Subtype.val : Sphere source → Vec (source + 1)) point) := by
    convert! injective_mvfderiv_subtypeVal_sphere (n := source) point
  rw [← composed, mfderiv_comp point backDiff (smooth.mdifferentiableAt (by simp))] at rank
  intro first second same
  apply rank
  exact congrArg (mfderiv (𝓡 target) 𝓘(ℝ, Vec (source + 1)) back (lift point)) same

end Cartan.SphereRankFromAmbientRecovery

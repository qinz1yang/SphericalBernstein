import Cartan.Lib.RoundPatchTangentCoordinates
import Cartan.Lib.RoundCodimensionTwoTrace

noncomputable section

open Cartan.Round Cartan.PatchCoordinates
open scoped InnerProductSpace Matrix

namespace Cartan.PatchTrace

variable {dim amb : ℕ}

def ambientTrace (form : LinearMap.BilinForm ℝ (Space amb)) : ℝ := ∑ idx, form (axis idx) (axis idx)

theorem sum_axis_pair (vec : Space amb) (linear : Space amb →ₗ[ℝ] ℝ) :
    ∑ idx, ⟪axis idx, vec⟫_ℝ * linear (axis idx) = linear vec := by
  simpa only [axis, EuclideanSpace.inner_single_left, one_mul, map_sum, map_smul, smul_eq_mul,
    RCLike.star_def, conj_trivial, mul_one] using congrArg linear (axis_expansion vec)

theorem projected_trace (radial normal : Space amb) (rr : ⟪radial, radial⟫_ℝ = 1)
    (nn : ⟪normal, normal⟫_ℝ = 1) (rn : ⟪radial, normal⟫_ℝ = 0) (form : LinearMap.BilinForm ℝ (Space amb)) :
    (∑ idx : Fin amb, let vec := axis idx - ⟪axis idx, radial⟫_ℝ • radial - ⟪axis idx, normal⟫_ℝ • normal
      form vec vec) = ambientTrace form - form radial radial - form normal normal := by
  let proj := LinearMap.id (R := ℝ) (M := Space amb) - (innerₗ _ radial).smulRight radial -
    (innerₗ _ normal).smulRight normal
  have formula (vec : Space amb) : proj vec = vec - ⟪vec, radial⟫_ℝ • radial - ⟪vec, normal⟫_ℝ • normal := by
    change vec - ⟪radial, vec⟫_ℝ • radial - ⟪normal, vec⟫_ℝ • normal = _
    rw [real_inner_comm vec radial, real_inner_comm vec normal]
  have pr : proj radial = 0 := by rw [formula, rr, rn]; simp
  have pn : proj normal = 0 := by rw [formula, nn, (real_inner_comm radial normal).trans rn]; simp
  have sumRight (vec : Space amb) : ∑ idx, ⟪axis idx, vec⟫_ℝ * form (axis idx) vec = form vec vec :=
    sum_axis_pair vec (form.flip vec)
  have sumLeft (vec : Space amb) : ∑ idx, ⟪axis idx, vec⟫_ℝ * form vec (proj (axis idx)) = form vec (proj vec) :=
    sum_axis_pair vec ((form vec).comp proj)
  simp only [← formula]
  calc
    _ = ∑ idx : Fin amb, form (axis idx) (proj (axis idx)) := by
      conv_lhs => arg 2; intro idx; lhs; rw [formula]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        sumLeft, pr, pn, map_zero, sub_zero]
    _ = _ := by
      simp only [formula, map_sub, map_smul, smul_eq_mul, Finset.sum_sub_distrib, sumRight, ambientTrace]

theorem mean_of_ambient_form {surface : Set (Space (dim + 2))} {patch : Patch dim (dim + 2)}
    {point normal : Space (dim + 2)} (atPatch : patch.At surface point) (atNormal : NormalAt patch normal)
    (unit : ‖point‖ = 1) (radialPerp : ∀ idx, ⟪first patch.chart patch.base idx, point⟫_ℝ = 0)
    (form : LinearMap.BilinForm ℝ (Space (dim + 2))) (entries : ∀ row col,
      secondForm patch.chart patch.base normal row col = form (first patch.chart patch.base row) (first patch.chart patch.base col)) :
    mean patch.chart patch.base normal = ambientTrace form - form point point - form normal normal := by
  have rr : ⟪point, point⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, unit, one_pow]
  have nn : ⟪normal, normal⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, atNormal.1, one_pow]
  have rn := atNormal.2.1
  rw [atPatch.1] at rn
  have frame := codimensionTwo_frame_trace (first patch.chart patch.base) point normal form
    (frame_independent atPatch) rr nn rn radialPerp atNormal.2.2
  rw [← projected_trace point normal rr nn rn form, frame]
  simp only [mean, shape, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, entries]
  rfl

end Cartan.PatchTrace

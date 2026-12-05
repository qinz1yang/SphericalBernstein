import Cartan.Lib.RoundPatchNormalLine
import Cartan.Lib.RoundFrameTangentProjection
import Cartan.Lib.SphericalPatchMeanPairings
import Cartan.Lib.TransverseRayEstimates

noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedSheetRayProjection

open Round

theorem unique_positive {dim : ℕ} {surface : Set (Space (dim+2))} {point ray left right : Space (dim+2)}
    {patch : Patch dim (dim+2)} (sphere : ∀ target ∈ surface, ‖target‖ = 1) (here : patch.At surface point)
    (leftNormal : NormalAt patch left) (rightNormal : NormalAt patch right)
    (leftPos : 0 < ⟪left,ray⟫_ℝ) (rightPos : 0 < ⟪right,ray⟫_ℝ) : right = left := by
  rcases RoundPatchNormalLine.unit_unique sphere here leftNormal rightNormal with same | opposite
  · exact same
  · rw [opposite,inner_neg_left] at rightPos
    linarith

theorem graph_normal {dim : ℕ} {surface : Set (Space (dim+2))} {chart field : Space dim → Space (dim+2)}
    {height : Space dim → ℝ} {coord : Space dim} {target oriented : Space (dim+2)}
    (sphere : ∀ point ∈ surface, ‖point‖ = 1)
    (here : (⟨graphChart chart field height,coord⟩ : Patch dim (dim+2)).At surface target)
    (unit : NormalAt (⟨graphChart chart field height,coord⟩ : Patch dim (dim+2)) oriented)
    (radial : ⟪target,normalDirection (chart coord) (field coord) (height coord)⟫_ℝ = 0)
    (positive : 0 < ⟪oriented,normalDirection (chart coord) (field coord) (height coord)⟫_ℝ) :
    graphNormal chart field height coord = oriented := by
  let patch : Patch dim (dim+2) := ⟨graphChart chart field height,coord⟩
  let ray := normalDirection (chart coord) (field coord) (height coord)
  have independent : LinearIndependent ℝ (first patch.chart coord) := by
    change LinearIndependent ℝ ((fderiv ℝ patch.chart coord).toLinearMap ∘ axis)
    apply LinearIndependent.map' _ _ (LinearMap.ker_eq_bot.mpr here.derivative_injective)
    have same : axis = (EuclideanSpace.basisFun (Fin dim) ℝ : Fin dim → Space dim) :=
      funext fun idx => (EuclideanSpace.basisFun_apply (Fin dim) ℝ idx).symm
    rw [same]
    exact (EuclideanSpace.basisFun (Fin dim) ℝ).toBasis.linearIndependent
  have length := sphere _ (SphericalPatchMeanPairings.at_mem here)
  have pair := FrameTangentProjection.tangentPart_eq target oriented ray independent
    (by rw [real_inner_self_eq_norm_sq,length,one_pow])
    (by rw [real_inner_self_eq_norm_sq,unit.1,one_pow])
    (here.1 ▸ unit.2.1) (SphericalPatchMeanPairings.sphere_jets sphere here).1 unit.2.2
  have projected : ray - tangentPart patch.chart coord ray = ⟪oriented,ray⟫_ℝ • oriented := by
    have tangent : ⟪ray,target⟫_ℝ = 0 := (real_inner_comm _ _).trans radial
    rw [pair,FrameTangentProjection.project,tangent,zero_smul,sub_zero]
    rw [show ⟪ray,oriented⟫_ℝ = ⟪oriented,ray⟫_ℝ from real_inner_comm _ _]
    abel
  change ‖ray - tangentPart patch.chart coord ray‖⁻¹ • (ray - tangentPart patch.chart coord ray) = oriented
  rw [projected,norm_smul,unit.1,mul_one,Real.norm_eq_abs,abs_of_pos positive,smul_smul,inv_mul_cancel₀ positive.ne',one_smul]

end Cartan.FoldedSheetRayProjection

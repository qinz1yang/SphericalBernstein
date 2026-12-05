import Cartan.Defs
import Cartan.Lib.AngularCylinderContactHessian
import Cartan.Lib.CylinderProjectedVectors

noncomputable section

open scoped InnerProductSpace

namespace Cartan.SlabPrincipalTensorBound

open AngularCylinder

theorem bound_of_diagonal {size : ℕ} {field : Point size → ℝ} {point : Point size} {bound : ℝ}
    (symmetry : ∀ left right, hessian field point left right = hessian field point right left)
    (diagonal : ∀ vec, |hessian field point vec vec| ≤ bound * length vec ^ 2) : hessianBound field point bound := by
  let form := Contact.hessianMap field point
  change ∀ left right, |hessian field point left right| ≤ _
  simp only [← Contact.hessianMap_apply] at symmetry diagonal ⊢
  have unitBound (left right : Point size) (hl : length left = 1) (hr : length right = 1) :
      |form left right| ≤ bound := by
    have plus := abs_le.mp (diagonal (left + right))
    have minus := abs_le.mp (diagonal (left - right))
    have lengths : length (left + right) ^ 2 + length (left - right) ^ 2 = 4 := by
      simp only [Contact.length_lp,WithLp.toLp_add,WithLp.toLp_sub] at hl hr ⊢
      rw [parallelogram_law_with_norm ℝ,hl,hr]; norm_num
    simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ← symmetry left right] at plus minus
    change |Contact.hessianMap field point left right| ≤ bound
    apply abs_le.mpr
    constructor <;> nlinarith only [plus.1,plus.2,minus.1,minus.2,congrArg (bound * ·) lengths]
  intro left right
  by_cases lzero : left = 0
  · simp [lzero,Contact.length_lp]
  by_cases rzero : right = 0
  · simp [rzero,Contact.length_lp]
  have normalize (vec : Point size) (nz : vec ≠ 0) : length ((length vec)⁻¹ • vec) = 1 := by
    simp [Contact.length_lp,norm_smul,abs_of_nonneg,nz]
  have positive (vec : Point size) (nz : vec ≠ 0) : 0 < length vec := by simpa [Contact.length_lp] using nz
  have scaled := unitBound _ _ (normalize left lzero) (normalize right rzero)
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul,abs_inv,
    abs_of_pos (positive left lzero),abs_of_pos (positive right rzero)] at scaled
  change |form left right| ≤ _
  calc
    _ = ((length right)⁻¹ * ((length left)⁻¹ * |form left right|)) * length left * length right := by
      field_simp [(positive left lzero).ne',(positive right rzero).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right scaled (positive left lzero).le) (positive right rzero).le

private theorem tangent_expansion {radial normal : Vec 6} {axes : Fin 4 → Vec 6}
    (full : Orthonormal ℝ (Fin.cons radial (Fin.cons normal axes))) (clock : ℝ) (vec : Point 6) :
    tangent (clock,radial) vec = vec.1 • ((1,0) : Point 6) + ⟪normal,vec.2⟫_ℝ • (0,normal) +
      ∑ index, ⟪axes index,vec.2⟫_ℝ • (0,axes index) := by
  have spatial := (fullFrameBasis full).sum_repr' vec.2
  simp only [fullFrameBasis,OrthonormalBasis.coe_mk] at spatial
  rw [Fin.sum_univ_succ] at spatial
  conv_lhs at spatial => arg 2; rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ] at spatial
  apply Prod.ext
  · simp [tangent,Prod.fst_sum]
  · simp only [tangent,Prod.snd_add,Prod.smul_snd,smul_zero,zero_add,Prod.snd_sum]
    conv_lhs => lhs; rw [← spatial]
    rw [add_sub_cancel_left]

set_option maxHeartbeats 900000 in
theorem from_columns {field : Point 6 → ℝ} {point : Point 6} {normal : Vec 6} {axes : Fin 4 → Vec 6}
    {clock mixed bound : ℝ} {bent : Fin 4 → ℝ}
    (unit : ⟪point.2,point.2⟫_ℝ = 1) (orth : Orthonormal ℝ axes)
    (full : Orthonormal ℝ (Fin.cons point.2 (Fin.cons normal axes)))
    (perp : ∀ index, ⟪axes index,point.2⟫_ℝ = 0)
    (timeCol : fderiv ℝ (grad field) point (1,0) = (clock,mixed • axes 0))
    (normalCol : fderiv ℝ (grad field) point (0,normal) = (0,-point.2))
    (axisCol : ∀ index, fderiv ℝ (grad field) point (0,axes index) =
      (if index = 0 then mixed else 0,bent index • axes index)) (nonneg : 0 ≤ bound)
    (bounded : ∀ (time : ℝ) (angular : Coords 4),
      |clock * time ^ 2 + 2 * mixed * time * angular 0 + ∑ index, bent index * angular index ^ 2| ≤
        bound * (time ^ 2 + ∑ index, angular index ^ 2)) : hessianBound field point bound := by
  let coeff := fun (vec : Point 6) (index : Fin 4) => ⟪axes index,vec.2⟫_ℝ
  have formula (left right : Point 6) : hessian field point left right =
      clock * left.1 * right.1 + mixed * (left.1 * coeff right 0 + right.1 * coeff left 0) +
        ∑ index, bent index * coeff left index * coeff right index := by
    let target := tangent point right
    have axisVals (index : Fin 4) : ⟪axes index,target.2⟫_ℝ = coeff right index := by
      simp [target,tangent,coeff,inner_sub_right,real_inner_smul_right,perp]
    have radialVal : ⟪point.2,target.2⟫_ℝ = 0 := Contact.tangent_mem unit right
    have decomp := tangent_expansion full point.1 left
    change tangent point left = _ at decomp
    change pairing (fderiv ℝ (grad field) point (tangent point left)) target = _
    rw [decomp]
    simp only [map_add,map_sum,map_smul,timeCol,normalCol,axisCol]
    change (pairingForm (_ + _ + _)) target = _
    simp only [map_add,map_sum,map_smul,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    change left.1 * (clock * right.1 + ⟪mixed • axes 0,target.2⟫_ℝ) +
      ⟪normal,left.2⟫_ℝ * (0 * right.1 + ⟪-point.2,target.2⟫_ℝ) +
      (∑ index, coeff left index * ((if index = 0 then mixed else 0) * right.1 +
        ⟪bent index • axes index,target.2⟫_ℝ)) = _
    simp only [real_inner_smul_left,inner_neg_left,radialVal,axisVals,zero_mul,neg_zero,add_zero,mul_zero,
      mul_add,Finset.sum_add_distrib,ite_mul,zero_mul,mul_ite,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring_nf
    congr 1
    apply Finset.sum_congr rfl; intro index _; ring
  apply bound_of_diagonal
  · intro left right
    rw [formula,formula right]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro index _; ring
  · intro vec
    have bessel := orth.sum_inner_products_le (s := Finset.univ) vec.2
    simp only [Real.norm_eq_abs,sq_abs] at bessel
    have size : vec.1 ^ 2 + ∑ index, coeff vec index ^ 2 ≤ length vec ^ 2 := by
      rw [Contact.length_sq,pairing,real_inner_self_eq_norm_sq,pow_two]
      exact add_le_add_right bessel _
    rw [formula]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left size nonneg)
    convert bounded vec.1 (coeff vec) using 1 <;> congr 1
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro index _; ring

end Cartan.SlabPrincipalTensorBound

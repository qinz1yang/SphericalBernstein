import Cartan.Lib.UnitCylinderChartCometric
import Cartan.Lib.AngularCylinderContactHessian

noncomputable section

open Set Matrix Submodule
open scoped InnerProductSpace

namespace Cartan.UnitCylinderTangentFrameBounds

open AngularCylinder

def combine (columns : Fin 6 → Point 6) (weights : Coords 6) : Point 6 :=
  ∑ index, weights index • columns index

theorem frame_expansion {point : Point 6} (unit : ‖point.2‖ = 1) {columns : Fin 6 → Point 6}
    (tangents : ∀ index, IsCylTangent point (columns index)) {metric : SqMat 6}
    (entries : ∀ row col, metric row col = pairing (columns row) (columns col)) (positive : metric.PosDef)
    {vec : Point 6} (tang : IsCylTangent point vec) : ∃ weights, combine columns weights = vec := by
  let lift := (WithLp.linearEquiv 2 ℝ (Point 6)).symm
  let radial := lift ((0,point.2) : Point 6)
  let family := fun index => lift (columns index)
  have pair (first second : Point 6) : ⟪lift first, lift second⟫_ℝ = pairing first second :=
    (Contact.pair_lp first second).symm
  have gramEq : gram ℝ family = metric := by
    ext row col
    exact (pair (columns row) (columns col)).trans (entries row col).symm
  have radialNe : radial ≠ 0 := by
    intro vanish
    have val : ⟪radial,radial⟫_ℝ = 1 := by rw [pair]; simp [pairing,unit]
    simp [vanish] at val
  have member {vec : Point 6} (perp : IsCylTangent point vec) : lift vec ∈ (ℝ ∙ radial)ᗮ := by
    apply mem_orthogonal_singleton_iff_inner_right.mpr
    rw [pair]
    simpa only [pairing, IsCylTangent, zero_mul, zero_add] using perp
  have subspace : span ℝ (range family) ≤ (ℝ ∙ radial)ᗮ :=
    span_le.mpr (by rintro _ ⟨index,rfl⟩; exact member (tangents index))
  have rank : Module.finrank ℝ (span ℝ (range family)) = 6 :=
    finrank_span_eq_card (det_gram_ne_zero_iff_linearIndependent.mp (gramEq ▸ positive.det_pos.ne'))
  have ranks := finrank_add_finrank_orthogonal (ℝ ∙ radial)
  rw [finrank_span_singleton radialNe] at ranks
  have total : Module.finrank ℝ (WithLp 2 (Point 6)) = 7 := by
    rw [(WithLp.linearEquiv 2 ℝ (Point 6)).finrank_eq]
    simp [Point,AngularCylinder.Vector]
  have full := Submodule.eq_of_le_of_finrank_le subspace (by omega)
  obtain ⟨weights,expansion⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (full.symm ▸ member tang)
  refine ⟨weights,lift.injective ?_⟩
  simpa only [combine,map_sum,map_smul] using expansion

theorem pair_combine_left (columns : Fin 6 → Point 6) (weights : Coords 6) (vec : Point 6) :
    pairing (combine columns weights) vec = ∑ index, weights index * pairing (columns index) vec := by
  change (Contact.cylPairMap (combine columns weights)) vec = _
  simp only [combine,map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul]
  rfl

theorem form_combine (form : Point 6 →L[ℝ] Point 6 →L[ℝ] ℝ) (columns : Fin 6 → Point 6)
    (left right : Coords 6) : form (combine columns left) (combine columns right) =
      ∑ row, left row * ∑ col, right col * form (columns row) (columns col) := by
  simp only [combine,map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem form_quadratic (form : Point 6 →L[ℝ] Point 6 →L[ℝ] ℝ) (columns : Fin 6 → Point 6)
    (matrix : SqMat 6) (entries : ∀ row col, form (columns row) (columns col) = matrix row col)
    (weights : Coords 6) : form (combine columns weights) (combine columns weights) = quadratic matrix weights := by
  rw [form_combine]
  simp only [quadratic, Matrix.mulVec, dotProduct, entries, mul_comm (weights _) (matrix _ _)]

theorem projected_square {point : Point 6} (unit : ‖point.2‖ = 1) (vec : Point 6) :
    pairing (tangent point vec) (tangent point vec) ≤ pairing vec vec := by
  rw [Contact.pair_tangent_left (tangent_mem unit vec)]
  simp only [pairing,tangent,inner_sub_right,real_inner_smul_right,real_inner_comm vec.2 point.2]
  nlinarith only [sq_nonneg (inner ℝ point.2 vec.2)]

theorem polar_bound {form : Point 6 →L[ℝ] Point 6 →L[ℝ] ℝ} {bound : ℝ}
    (symm : ∀ left right, form left right = form right left)
    (diagonal : ∀ vec, |form vec vec| ≤ bound * pairing vec vec) (left right : Point 6) :
    |form left right| ≤ bound * length left * length right := by
  have weak (first second : Point 6) : |form first second| ≤ bound * (pairing first first + pairing second second) / 2 := by
    have plus := diagonal (first + second)
    have minus := diagonal (first - second)
    simp only [abs_le,map_add,map_sub,_root_.add_apply,_root_.sub_apply,
      dot_add_left,dot_add_right,dot_sub_left,dot_sub_right,symm second first] at plus minus
    exact abs_le.mpr ⟨by linarith only [plus.1,minus.2],by linarith only [plus.2,minus.1]⟩
  by_cases hz : length left = 0
  · have zero := eq_zero_of_dot_self (vec := left) (by rw [← length_sq,hz]; norm_num)
    simp [zero, length, pairing]
  by_cases hz' : length right = 0
  · have zero := eq_zero_of_dot_self (vec := right) (by rw [← length_sq,hz']; norm_num)
    simp [zero, length, pairing]
  let first := (length left)⁻¹ • left
  let second := (length right)⁻¹ • right
  have estimate : |form first second| ≤ bound := by
    have eqn := weak first second
    rw [Contact.normalized_self hz,Contact.normalized_self hz'] at eqn
    linarith
  have eqn : form left right = length left * (length right * form first second) := by
    simp [first,second,map_smul,smul_eq_mul,hz,hz',mul_left_comm]
  rw [eqn,abs_mul,abs_mul,abs_of_nonneg (length_nonneg left),abs_of_nonneg (length_nonneg right)]
  calc
    _ ≤ length left * (length right * bound) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left estimate (length_nonneg right)) (length_nonneg left)
    _ = _ := by ring

theorem hessian_test {point : Point 6} {field : Point 6 → ℝ} (unit : ‖point.2‖ = 1)
    {columns : Fin 6 → Point 6} (tangents : ∀ index, IsCylTangent point (columns index))
    {metric matrix : SqMat 6} (entries : ∀ row col, metric row col = pairing (columns row) (columns col))
    (positive : metric.PosDef) (values : ∀ row col, hessian field point (columns row) (columns col) = matrix row col)
    (symm : ∀ row col, matrix row col = matrix col row) {bound : ℝ} (nonneg : 0 ≤ bound)
    (diagonal : ∀ weights, |quadratic matrix weights| ≤ bound * quadratic metric weights) :
    hessianBound field point bound := by
  let form := Contact.hessianMap field point
  have unitSq : inner ℝ point.2 point.2 = 1 := by simp [unit]
  have project (left right : Point 6) : form left right = form (tangent point left) (tangent point right) := by
    simp only [form,Contact.hessianMap_apply, Contact.hessian_tangent_left unitSq, Contact.hessian_tangent_right unitSq]
  have expand (vec : Point 6) := frame_expansion unit tangents entries positive (tangent_mem unit vec)
  have onColumns (row col) : form (columns row) (columns col) = matrix row col :=
    (Contact.hessianMap_apply ..).trans (values row col)
  have symmetry (left right : Point 6) : form left right = form right left := by
    obtain ⟨first,eqFirst⟩ := expand left
    obtain ⟨second,eqSecond⟩ := expand right
    rw [project left right,project right left,← eqFirst,← eqSecond]
    change _ = form.flip (combine columns first) (combine columns second)
    rw [form_combine form, form_combine form.flip]
    simp only [ContinuousLinearMap.flip_apply,onColumns]
    exact Finset.sum_congr rfl (fun row _ => congrArg (first row * ·)
      (Finset.sum_congr rfl fun col _ => congrArg (second col * ·) (symm row col)))
  have single (vec : Point 6) : |form vec vec| ≤ bound * pairing vec vec := by
    obtain ⟨weights,eqn⟩ := expand vec
    have estimate := diagonal weights
    rw [← form_quadratic form columns matrix onColumns,
      ← form_quadratic Contact.cylPairMap columns metric (fun row col => (entries row col).symm),eqn] at estimate
    rw [project vec vec]
    exact estimate.trans (mul_le_mul_of_nonneg_left (projected_square unit vec) nonneg)
  intro left right
  exact (Contact.hessianMap_apply field point left right) ▸ polar_bound symmetry single left right

end Cartan.UnitCylinderTangentFrameBounds

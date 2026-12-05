import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.BindingTraceCofactorChange

noncomputable section

open Set Submodule Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.FoldedNormalSectionAlgebra

open PhysicalChamberJets

abbrev Plane := ℝ × ℝ

def coefficients (velocity : Plane) : Fin 2 → ℝ := ![velocity.1, velocity.2]

theorem expand (velocity : Plane) : (∑ index, coefficients velocity index • axis index) = velocity := by
  ext <;> simp [coefficients, axis, Fin.sum_univ_two]

theorem gram_eval (tangent : Plane →L[ℝ] Vec 4) (velocity : Plane) :
    quadratic (Matrix.gram ℝ (fun index => tangent (axis index))) (coefficients velocity) = ‖tangent velocity‖ ^ 2 := by
  conv_rhs => rw [← expand velocity, map_sum, ← real_inner_self_eq_norm_sq]
  simp only [quadratic, Matrix.gram_apply, Matrix.mulVec, dotProduct, map_smul, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  rw [real_inner_comm (tangent (axis first)) (tangent (axis second))]; ring

theorem hessian_eval (hessian : Plane →L[ℝ] Plane →L[ℝ] Vec 4) (normal : Vec 4) (velocity : Plane) :
    quadratic (Matrix.of (fun first second => ⟪hessian (axis first) (axis second), normal⟫_ℝ))
      (coefficients velocity) = ⟪hessian velocity velocity, normal⟫_ℝ := by
  have decomposed : velocity = velocity.1 • axis 0 + velocity.2 • axis 1 := by
    simpa [Fin.sum_univ_two, coefficients] using (expand velocity).symm
  conv_rhs => rw [decomposed]
  simp [quadratic, Matrix.mulVec, dotProduct, Fin.sum_univ_two, coefficients, inner_add_left,
    real_inner_smul_left]
  ring

theorem abs_quadratic {bound : ℝ} {metric form : SqMat 2}
    (lower : (bound • metric + form).PosDef) (upper : (bound • metric - form).PosDef) (vec : Coords 2) :
    |quadratic form vec| ≤ bound * quadratic metric vec := by
  have lo := lower.posSemidef.dotProduct_mulVec_nonneg vec
  have hi := upper.posSemidef.dotProduct_mulVec_nonneg vec
  simp only [star_trivial, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at lo hi
  exact abs_le.mpr ⟨by unfold quadratic; linarith, by unfold quadratic; linarith⟩

theorem injective_of_gram {tangent : Plane →L[ℝ] Vec 4}
    (positive : (Matrix.gram ℝ (fun index => tangent (axis index))).PosDef) : Function.Injective tangent := by
  apply (injective_iff_map_eq_zero tangent).mpr
  intro vec zero
  by_contra ne
  have nc : coefficients vec ≠ 0 := by
    intro h
    apply ne
    rw [← expand vec, h]; simp
  have hp := positive.dotProduct_mulVec_pos nc
  rw [star_trivial] at hp
  change 0 < quadratic _ _ at hp
  simp [gram_eval, zero] at hp

theorem compact_sign {points : Field (Vec 4)} {pair : Plane} (normal : Vec 4)
    (unitPoint : ‖points pair.1 pair.2‖ = 1) (unitNormal : ‖normal‖ = 1)
    (perp : ⟪points pair.1 pair.2, normal⟫_ℝ = 0)
    (radial : ∀ index, ⟪derivAxis index points pair.1 pair.2, points pair.1 pair.2⟫_ℝ = 0)
    (tangential : ∀ index, ⟪derivAxis index points pair.1 pair.2, normal⟫_ℝ = 0)
    (positive : (Matrix.gram ℝ (fun index => derivAxis index points pair.1 pair.2)).PosDef) :
    compactNormal points pair.1 pair.2 = normal ∨ compactNormal points pair.1 pair.2 = -normal := by
  let point := points pair.1 pair.2
  let columns := fun index => derivAxis index points pair.1 pair.2
  let rows : Fin 3 → Vec 4 := Fin.cons point columns
  have indep := Matrix.linearIndependent_of_posDef_gram positive
  have perpSpan : span ℝ (range columns) ≤ (ℝ ∙ point)ᗮ :=
    span_le.mpr (by rintro _ ⟨index, rfl⟩; exact mem_orthogonal_singleton_iff_inner_left.mpr (radial index))
  have indepRows : LinearIndependent ℝ rows := indep.finCons (by
    intro mem
    have orth := mem_orthogonal_singleton_iff_inner_left.mp (perpSpan mem)
    rw [real_inner_self_eq_norm_sq, show ‖point‖ = 1 from unitPoint] at orth
    norm_num at orth)
  let cof := RoundPatchNormalLine.cofactor rows
  have cfNonzero : cof ≠ 0 := RoundPatchNormalLine.cofactor_ne_zero indepRows
  have rawEq : BindingTraceCofactorChange.raw point (columns 0) (columns 1) = -cof := by
    rw [BindingTraceCofactorChange.raw_eq_neg]
    congr 2
    funext index
    fin_cases index <;> rfl
  change direction (BindingTraceCofactorChange.raw point (columns 0) (columns 1)) = _ ∨ _
  change direction (BindingTraceCofactorChange.raw point (columns 0) (columns 1)) = normal ∨
    direction (BindingTraceCofactorChange.raw point (columns 0) (columns 1)) = -normal
  rw [rawEq]
  let line := (span ℝ (range rows))ᗮ
  have rank : Module.finrank ℝ line = 1 := by
    have eq := finrank_add_finrank_orthogonal (span ℝ (range rows))
    rw [finrank_span_eq_card indepRows, Fintype.card_fin, finrank_euclideanSpace_fin] at eq
    dsimp [line]; omega
  have inLine (value : Vec 4) (orth : ∀ index, ⟪rows index, value⟫_ℝ = 0) : value ∈ line := by
    have sub : span ℝ (range rows) ≤ (ℝ ∙ value)ᗮ :=
      span_le.mpr (by rintro _ ⟨index, rfl⟩; exact mem_orthogonal_singleton_iff_inner_left.mpr (orth index))
    exact fun _ hv => mem_orthogonal_singleton_iff_inner_left.mp (sub hv)
  have nmem : normal ∈ line := inLine normal (fun index => Fin.cases perp tangential index)
  have cmem : direction (-cof) ∈ line := inLine _ (fun index => by
    simp only [direction, real_inner_smul_right, inner_neg_right,
      show ⟪rows index, cof⟫_ℝ = 0 from RoundPatchNormalLine.cofactor_perp rows index, neg_zero, mul_zero])
  have unitC : ‖direction (-cof)‖ = 1 := by simp [direction, norm_smul, cfNonzero]
  let nor : line := ⟨normal, nmem⟩
  have nz : nor ≠ 0 := fun h => (norm_ne_zero_iff.mp (unitNormal.trans_ne one_ne_zero)) (congrArg Subtype.val h)
  obtain ⟨scale, heq⟩ := (finrank_eq_one_iff_of_nonzero' nor nz).mp rank ⟨_, cmem⟩
  have eqn : scale • normal = direction (-cof) := congrArg Subtype.val heq
  have hn := congrArg norm eqn
  rw [norm_smul, unitNormal, unitC, mul_one, Real.norm_eq_abs, abs_eq (by norm_num : (0:ℝ) ≤ 1)] at hn
  rcases hn with rfl | rfl <;> simp_all

theorem range_of_perp {tangent : Plane →L[ℝ] Vec 4} (rank : Function.Injective tangent)
    {point normal : Vec 4} (nonzero : point ≠ 0) (nonzeroNormal : normal ≠ 0) (ortho : ⟪point, normal⟫_ℝ = 0)
    (perpPoint : ∀ vel, ⟪point, tangent vel⟫_ℝ = 0) (perpNormal : ∀ vel, ⟪normal, tangent vel⟫_ℝ = 0)
    {value : Vec 4} (hv : ⟪point, value⟫_ℝ = 0) (hn : ⟪normal, value⟫_ℝ = 0) : ∃ vel, tangent vel = value := by
  let frame : Fin 2 → Vec 4 := ![point, normal]
  have indep : LinearIndependent ℝ frame := linearIndependent_of_ne_zero_of_inner_eq_zero
    (by intro index; fin_cases index <;> assumption) (by
      intro first second different
      fin_cases first <;> fin_cases second <;> first | exact (different rfl).elim | exact ortho | exact (real_inner_comm ..).trans ortho)
  let plane := span ℝ (range frame)
  have mem (vec : Vec 4) (hp : ⟪point, vec⟫_ℝ = 0) (hn : ⟪normal, vec⟫_ℝ = 0) : vec ∈ planeᗮ := by
    have sub : plane ≤ (ℝ ∙ vec)ᗮ := by
      apply span_le.mpr
      rintro _ ⟨index, rfl⟩
      apply mem_orthogonal_singleton_iff_inner_left.mpr
      fin_cases index <;> assumption
    exact fun _ hm => mem_orthogonal_singleton_iff_inner_left.mp (sub hm)
  have sub : LinearMap.range tangent.toLinearMap ≤ planeᗮ := by
    rintro _ ⟨vel, rfl⟩
    exact mem _ (perpPoint vel) (perpNormal vel)
  have planeRank : Module.finrank ℝ plane = 2 := finrank_span_eq_card indep
  have rankRange : Module.finrank ℝ (LinearMap.range tangent.toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj rank, Module.finrank_prod]; simp
  have rankSum := finrank_add_finrank_orthogonal plane
  have eq := Submodule.eq_of_le_of_finrank_le sub (by rw [rankRange]; simp [planeRank] at rankSum; omega)
  change value ∈ LinearMap.range tangent.toLinearMap
  rw [eq]; exact mem value hv hn

theorem norm_of_diagonal {tangent variation : Plane →L[ℝ] Vec 4} {bound : ℝ} (nonnegative : 0 ≤ bound)
    (range : ∀ vel, ∃ arg, tangent arg = variation vel)
    (symmetry : ∀ vec arg, ⟪variation vec, tangent arg⟫_ℝ = ⟪variation arg, tangent vec⟫_ℝ)
    (diag : ∀ vel, |⟪variation vel, tangent vel⟫_ℝ| ≤ bound * ‖tangent vel‖ ^ 2) (vel : Plane) :
    ‖variation vel‖ ≤ bound * ‖tangent vel‖ := by
  by_cases zero : variation vel = 0
  · rw [zero, norm_zero]; exact mul_nonneg nonnegative (norm_nonneg _)
  have pos := norm_pos_iff.mpr zero
  obtain ⟨arg, hit⟩ := range vel
  let scale := ‖tangent vel‖ / ‖variation vel‖
  let unitArg := scale • arg
  have same : ‖tangent unitArg‖ = ‖tangent vel‖ := by
    simp [unitArg, scale, norm_smul, hit, pos.ne']
  have lo := (abs_le.mp (diag (vel - unitArg))).1
  have hi := (abs_le.mp (diag (vel + unitArg))).2
  simp only [map_sub, map_add, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    norm_add_sq_real, norm_sub_sq_real, same, ← symmetry vel unitArg] at lo hi
  have boundInner : ⟪variation vel, tangent unitArg⟫_ℝ ≤ bound * ‖tangent vel‖ ^ 2 := by linarith
  have eq : ⟪variation vel, tangent unitArg⟫_ℝ = ‖tangent vel‖ * ‖variation vel‖ := by
    rw [show tangent unitArg = scale • variation vel by rw [← hit]; exact map_smul tangent scale arg,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [scale]; field_simp
  rw [eq] at boundInner
  by_cases small : tangent vel = 0
  · have bad := symmetry vel arg
    rw [hit, small, inner_zero_right, real_inner_self_eq_norm_sq] at bad
    nlinarith only [bad, sq_pos_of_pos pos]
  · exact le_of_mul_le_mul_left (a := ‖tangent vel‖) (by linarith only [boundInner]) (norm_pos_iff.mpr small)

end Cartan.FoldedNormalSectionAlgebra

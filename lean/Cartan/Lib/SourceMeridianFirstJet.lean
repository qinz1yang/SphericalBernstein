import Cartan.Lib.FoldedSourceTraceJets
import Cartan.Lib.PhysicalChamberJets

noncomputable section

open Function
open scoped InnerProductSpace

namespace Cartan.SourceMeridianFirstJet

open FoldedSourceTraceJets FoldedMeridianCofactor

theorem frame_of_rank {points : Field (Vec 4)} {site : Site}
    (smooth : DifferentiableAt ℝ (uncurry points) site) (unit : ∀ arg : Site, ‖uncurry points arg‖ = 1)
    (rank : Injective (fderiv ℝ (uncurry points) site)) : fixedFrame points site := by
  let linear := fderiv ℝ (uncurry points) site
  let base := points site.1 site.2
  let first := derivAxis 0 points site.1 site.2
  let second := derivAxis 1 points site.1 site.2
  have left : first = linear (1,0) := PhysicalChamberJets.axis_eq_fderiv smooth 0
  have right : second = linear (0,1) := PhysicalChamberJets.axis_eq_fderiv smooth 1
  have ind : LinearIndependent ℝ (![first,second] : Fin 2 → Vec 4) := by
    rw [linearIndependent_fin2]
    constructor
    · intro zero
      have impossible := rank ((right.symm.trans zero).trans linear.map_zero.symm)
      exact one_ne_zero (congrArg Prod.snd impossible)
    · intro scalar eqn
      change scalar • second = first at eqn
      rw [left, right, ← map_smul] at eqn
      have impossible := congrArg Prod.fst (rank eqn)
      simpa using impossible
  have metricEq : metric points site = Matrix.gram ℝ ![first,second] := by
    ext row col
    fin_cases row <;> fin_cases col <;> rfl
  have gram := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr ind
  refine ⟨metricEq.symm ▸ gram, ?_⟩
  have perp {curve : ℝ → Vec 4} {arg : ℝ} (hd : DifferentiableAt ℝ curve arg)
      (length : ∀ t, ‖curve t‖ = 1) : ⟪curve arg, deriv curve arg⟫_ℝ = 0 := by
    have constant : (fun t => ⟪curve t,curve t⟫_ℝ) = fun _ => (1 : ℝ) := by
      funext t; rw [real_inner_self_eq_norm_sq, length, one_pow]
    have eqn := deriv_inner_apply ℝ hd hd
    rw [constant, deriv_const, real_inner_comm (curve arg) (deriv curve arg)] at eqn
    linarith
  have p : ⟪base, first⟫_ℝ = 0 := perp (curve := fun t => points t site.2)
    (smooth.comp (f := fun t => (t,site.2)) site.1 (by fun_prop)) (fun t => unit (t,site.2))
  have q : ⟪base, second⟫_ℝ = 0 := perp (curve := points site.1)
    (smooth.comp (f := fun t => (site.1,t)) site.2 (by fun_prop)) (fun t => unit (site.1,t))
  have baseUnit : ‖base‖ = 1 := unit site
  intro zero
  have sq := area_sq base first second
  rw [show areaNormal base first second = 0 from zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at sq
  apply gram
  rw [Matrix.det_fin_two]
  rw [Matrix.det_fin_three] at sq
  simp only [Matrix.gram_apply, Matrix.cons_val, real_inner_self_eq_norm_sq, baseUnit, one_pow, p, q,
    zero_mul, one_mul, add_zero, sub_zero] at sq ⊢
  linarith only [sq]

end Cartan.SourceMeridianFirstJet

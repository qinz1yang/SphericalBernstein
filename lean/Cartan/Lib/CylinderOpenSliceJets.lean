import Cartan.Lib.CylinderBranchJetBounds
import Cartan.Lib.CylinderInteriorPartialJets

noncomputable section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.CylinderOpenSliceJets

theorem direction_regular {dim : ℕ} {order : ℕ∞ω} {pos : ℝ × ℝ} {vector : ℝ × ℝ → Vec dim}
    (regular : ContDiffAt ℝ order vector pos) (nonzero : vector pos ≠ 0) :
    ContDiffAt ℝ order (fun arg => direction (vector arg)) pos :=
  ((regular.norm ℝ nonzero).inv (norm_ne_zero_iff.mpr nonzero)).smul regular

theorem branch_nondegenerate {data : MovingData} {param : ℝ} (branch : branchNorm data param)
    {pos : ℝ × ℝ} (inside : pos.2 ∈ Ioo 0 (Real.pi/6)) :
    let points := angularSlice data param
    derivAxis 1 points pos.1 pos.2 ≠ 0 ∧ points pos.1 pos.2 ≠ 0 ∧
      ∀ idx, sliceGap (points pos.1 pos.2) idx ≠ 0 := by
  let points := angularSlice data param
  obtain ⟨len, mass, _, _, _, _⟩ := branch pos.1 pos.2 inside
  have tangent : derivAxis 1 points pos.1 pos.2 ≠ 0 := by
    intro vanish
    have lower := len.1
    change 1/256 ≤ ‖derivAxis 1 points pos.1 pos.2‖ ^ 2 at lower
    rw [vanish, norm_zero] at lower; norm_num at lower
  have prodNe : (∏ idx : Fin 3, sliceGap (points pos.1 pos.2) idx) ≠ 0 := by
    intro vanish
    have lower := mass.1
    change 1/256 ≤ (‖derivAxis 1 points pos.1 pos.2‖ * (∏ idx : Fin 3, sliceGap (points pos.1 pos.2) idx) /
      Real.cos (3 * pos.2)) * _ at lower
    rw [vanish, mul_zero, zero_div, zero_mul] at lower; norm_num at lower
  have gaps := Finset.prod_ne_zero_iff.mp prodNe
  refine ⟨tangent, ?_, fun idx => gaps idx (Finset.mem_univ idx)⟩
  intro vanish
  change points pos.1 pos.2 = 0 at vanish
  have gap0 := gaps 0 (Finset.mem_univ 0)
  change points pos.1 pos.2 0 ≠ 0 at gap0
  exact gap0 (by rw [vanish]; rfl)

private theorem unit_point {data : MovingData} {param : ℝ} (branch : branchNorm data param)
    {pos : ℝ × ℝ} (inside : pos.2 ∈ Ioo 0 (Real.pi/6)) : ‖angularSlice data param pos.1 pos.2‖ = 1 := by
  apply NormedSpace.norm_normalize_eq_one_iff.mpr
  intro vanish
  exact (branch_nondegenerate branch inside).2.1 (by dsimp only [angularSlice]; rw [vanish]; simp [direction])

private theorem cross_regular {pos : ℝ × ℝ} {order : ℕ∞ω} {left right : ℝ × ℝ → Vec 3}
    (hl : ContDiffAt ℝ order left pos) (hr : ContDiffAt ℝ order right pos) :
    ContDiffAt ℝ order (fun q => crossVec (left q) (right q)) pos := by
  have leftSlot := (contDiffAt_piLp 2).mp hl
  have rightSlot := (contDiffAt_piLp 2).mp hr
  apply (contDiffAt_piLp 2).mpr
  intro idx
  fin_cases idx <;> simp [crossVec, cross_apply] <;> fun_prop

private theorem cross_ne {point tangent : Vec 3} (unit : ‖point‖ = 1) (nonzero : tangent ≠ 0)
    (orthogonal : ⟪point,tangent⟫_ℝ = 0) : crossVec point tangent ≠ 0 := by
  have dot_eq (first second : Vec 3) : first.ofLp ⬝ᵥ second.ofLp = ⟪first,second⟫_ℝ := by
    rw [real_inner_comm second first, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have identity := cross_dot_cross point.ofLp tangent.ofLp point.ofLp tangent.ofLp
  change (crossVec point tangent).ofLp ⬝ᵥ (crossVec point tangent).ofLp = _ at identity
  simp only [dot_eq, real_inner_self_eq_norm_sq, unit, orthogonal, one_pow, one_mul, zero_mul, sub_zero] at identity
  intro vanish
  rw [vanish, norm_zero] at identity
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr nonzero)]

private theorem gap_regular {pos : ℝ × ℝ} {order : ℕ∞ω} {vector : ℝ × ℝ → Vec 3}
    (regular : ContDiffAt ℝ order vector pos) (idx : Fin 3) : ContDiffAt ℝ order (fun q => sliceGap (vector q) idx) pos := by
  have coords := (contDiffAt_piLp 2).mp regular
  fin_cases idx <;> simp [sliceGap, gap] <;> fun_prop

theorem fixedJet_continuousAt {data : MovingData} {param : ℝ} (nonneg : 0 ≤ param) (branch : branchNorm data param)
    {pos : ℝ × ℝ} (inside : pos.2 ∈ Ioo 0 (Real.pi/6))
    (regular : ContDiffAt ℝ 2 (Function.uncurry (angularSlice data param)) pos)
    (shift : ℝ) (vel : Coords 2) (value : ℝ) : ContinuousAt
      (fun q : ℝ × ℝ => (shiftedForm data param shift q.1 q.2).eval vel value) pos := by
  let points := angularSlice data param
  let point := Function.uncurry points
  let tangent := Function.uncurry (derivAxis 1 points)
  let velocity := fun q : ℝ × ℝ => timeRate param q.1 • derivAxis 0 points q.1 q.2
  let normal := Function.uncurry (sliceNormal points)
  let sl := fun q : ℝ × ℝ => measureSlice points param q.1 q.2
  obtain ⟨tangentNe, _, gaps⟩ := branch_nondegenerate branch inside
  change tangent pos ≠ 0 at tangentNe
  have lenNe := norm_ne_zero_iff.mpr tangentNe
  have pointOne : ContDiffAt ℝ 1 point pos := regular.of_le (by norm_num)
  have tanOne : ContDiffAt ℝ 1 tangent pos := CylinderInteriorPartialJets.axis_regular 1 regular
  have velOne : ContDiffAt ℝ 1 velocity pos := by
    have rateOne : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => timeRate param q.1) pos := by
      unfold timeRate
      fun_prop (disch := first | positivity | have := Real.exp_pos (2 * pos.1); positivity)
    exact rateOne.smul (CylinderInteriorPartialJets.axis_regular 0 regular)
  have curve : DifferentiableAt ℝ (points pos.1) pos.2 :=
    (pointOne.comp pos.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  have unitGerm : (fun z => ‖points pos.1 z‖ ^ 2) =ᶠ[𝓝 pos.2] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds inside] with z hz
    rw [unit_point (pos := (pos.1,z)) branch hz, one_pow]
  have orth := curve.hasDerivAt.norm_sq.deriv
  rw [unitGerm.deriv_eq, deriv_const] at orth
  have crossNe : crossVec (point pos) (tangent pos) ≠ 0 := cross_ne (unit_point branch inside) tangentNe (by
    change ⟪points pos.1 pos.2, deriv (points pos.1) pos.2⟫_ℝ = 0; linarith)
  have normalOne : ContDiffAt ℝ 1 normal pos := direction_regular (cross_regular pointOne tanOne) crossNe
  have lenOne : ContDiffAt ℝ 1 (fun q => (sl q).length) pos := tanOne.norm ℝ tangentNe
  have speedOne : ContDiffAt ℝ 1 (fun q => (sl q).speed) pos := velOne.inner ℝ normalOne
  have drift : ContinuousAt (fun q => (sl q).drift) pos :=
    ((velOne.inner ℝ tanOne).div (lenOne.pow 2) (pow_ne_zero 2 lenNe)).continuousAt
  have speedZ : ContinuousAt (fun q : ℝ × ℝ => deriv (fun z => (measureSlice points param q.1 z).speed) q.2) pos :=
    (CylinderInteriorPartialJets.axis_regular (field := fun x z => (measureSlice points param x z).speed)
      (order := 0) 1 speedOne).continuousAt
  have second : ContDiffAt ℝ 0 (Function.uncurry (derivAxis 1 (derivAxis 1 points))) pos :=
    CylinderInteriorPartialJets.axis_regular 1 tanOne
  have curv (idx : Fin 4) : ContinuousAt (fun q => (sl q).curv idx) pos := by
    refine Fin.cases ?_ (fun k => ?_) idx
    · exact (second.continuousAt.inner normalOne.continuousAt).div (lenOne.pow 2).continuousAt (pow_ne_zero 2 lenNe)
    · exact ((gap_regular normalOne k).continuousAt.neg).div (gap_regular pointOne k).continuousAt (gaps k)
  have cosPos : 0 < Real.cos (3*pos.2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [inside.1, Real.pi_pos], by linarith [inside.2]⟩
  have gapProd : ContinuousAt (fun q => ∏ idx : Fin 3, sliceGap (point q) idx) pos := by
    rw [show (fun q => ∏ idx : Fin 3, sliceGap (point q) idx) =
        fun q => sliceGap (point q) 0 * sliceGap (point q) 1 * sliceGap (point q) 2 by
      funext q; simp [Fin.prod_univ_three, mul_assoc]]
    exact (((gap_regular pointOne 0).mul (gap_regular pointOne 1)).mul (gap_regular pointOne 2)).continuousAt
  have jac : ContinuousAt (fun q => (sl q).jac) pos :=
    (lenOne.continuousAt.mul gapProd).div (by fun_prop) cosPos.ne'
  have len := lenOne.continuousAt
  have speed := speedOne.continuousAt
  have sumCurv : ContinuousAt (fun q => ∑ idx, (sl q).curv idx) pos := by fun_prop
  have sqCurv : ContinuousAt (fun q => ∑ idx, (sl q).curv idx ^ 2) pos := by fun_prop
  have sqPos : 0 < 1 + (sl pos).speed ^ 2 := by positivity
  have lengths : (sl pos).length ≠ 0 := lenNe
  simp only [CylinderBranchJetBounds.shiftedForm_eval]
  let speedDeriv := fun q : ℝ × ℝ => deriv (fun z => (measureSlice points param q.1 z).speed) q.2
  change ContinuousAt speedDeriv pos at speedZ
  change ContinuousAt (fun q => CylinderBranchJetBounds.jetDensity (sl q) (speedDeriv q) shift vel value) pos
  dsimp only [CylinderBranchJetBounds.jetDensity]
  fun_prop (disch := first | positivity | exact pow_ne_zero _ lengths | exact mul_ne_zero sqPos.ne' (pow_ne_zero _ lengths))

end Cartan.CylinderOpenSliceJets

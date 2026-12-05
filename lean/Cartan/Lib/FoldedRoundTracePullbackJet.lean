import Cartan.Lib.FoldedBufferedTube
import Cartan.Lib.PhysicalChamberJets

noncomputable section

namespace Cartan.FoldedRoundTracePullbackJet

open Function Filter Topology Set

private theorem linear_components {field : Field ℝ} {square : ℝ × ℝ}
    (smooth : DifferentiableAt ℝ (uncurry field) square) (first second : ℝ) :
    fderiv ℝ (uncurry field) square (first, second) =
      first * derivAxis 0 field square.1 square.2 + second * derivAxis 1 field square.1 square.2 := by
  rw [PhysicalChamberJets.axis_eq_fderiv smooth, PhysicalChamberJets.axis_eq_fderiv smooth]
  have coords : (first,second) = first • PhysicalChamberJets.axis 0 + second • PhysicalChamberJets.axis 1 := by
    simp [PhysicalChamberJets.axis, Prod.smul_mk, Prod.mk_add_mk]
  rw [coords, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem along_curve {field : Field ℝ} {beta label : ℝ → ℝ} {base betaRate labelRate : ℝ}
    (betaDiff : HasDerivAt beta betaRate base) (labelDiff : HasDerivAt label labelRate base)
    (inside : interior (beta base) (label base))
    (regular : DifferentiableAt ℝ (uncurry field) (Real.sin (beta base) ^ 2, Real.sin (3 * label base) ^ 2)) :
    let grad := traceGrad field (Real.sin (beta base) ^ 2) (Real.sin (3 * label base) ^ 2)
    HasDerivAt (fun arg => Real.sin (beta arg) * Real.sin (3 * label arg) *
      field (Real.sin (beta arg) ^ 2) (Real.sin (3 * label arg) ^ 2))
      (grad 0 * betaRate + grad 1 * Real.sin (beta base) * labelRate) base := by
  intro grad
  have radius := betaDiff.sin
  have sine := (labelDiff.const_mul 3).sin
  have square := (radius.pow 2).prodMk (sine.pow 2)
  have chain := regular.hasFDerivAt.comp_hasDerivAt base square
  have full := (radius.mul sine).mul chain
  have angular : 3 * label base ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨by linarith [inside.2.1], by linarith [inside.2.2]⟩
  have cs (angle : ℝ) : 1 - Real.sin angle ^ 2 = Real.cos angle ^ 2 := by linarith only [Real.sin_sq_add_cos_sq angle]
  have cosPos {angle : ℝ} (bounds : angle ∈ Ioo (0 : ℝ) (Real.pi / 2)) : 0 < Real.cos angle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [bounds.1, Real.pi_pos], bounds.2⟩
  have sinPos := Real.sin_pos_of_pos_of_lt_pi angular.1 (by linarith [angular.2, Real.pi_pos])
  convert full using 1 <;> try rfl
  rw [linear_components regular]
  simp only [grad, traceGrad, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithLp.ofLp_toLp, smul_eq_mul, cs, ← mul_pow, Real.sqrt_sq (mul_pos (cosPos inside.1) sinPos).le,
    Real.sqrt_sq (cosPos angular).le, uncurry_def, comp_apply, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]
  ring

theorem coordinate_product {data : MovingData} {param : ℝ} {field : Field ℝ} {mult : Bool}
    {coord : Coords 6} (betaDiff : DifferentiableAt ℝ (fun pos : Coords 6 => sourceBeta data param (pos 0) (pos 1)) coord)
    (multDiff : DifferentiableAt ℝ (conversion data param mult) coord)
    (inside : interior (sourceBeta data param (coord 0) (coord 1)) (coord 1))
    (regular : DifferentiableAt ℝ (uncurry field)
      (Real.sin (sourceBeta data param (coord 0) (coord 1)) ^ 2, Real.sin (3 * coord 1) ^ 2)) :
    let beta := fun pos : Coords 6 => sourceBeta data param (pos 0) (pos 1)
    let val := fun pos : Coords 6 => Real.sin (beta pos) * Real.sin (3 * pos 1) *
      field (Real.sin (beta pos) ^ 2) (Real.sin (3 * pos 1) ^ 2)
    let grad := traceGrad field (Real.sin (beta coord) ^ 2) (Real.sin (3 * coord 1) ^ 2)
    coordinateDeriv (fun pos => conversion data param mult pos * val pos) coord =
      Folded.forceJet data param mult coord (val coord) (grad 0) (grad 1) := by
  intro beta val grad
  funext index
  let line := Function.update coord index
  have baseEq : line (coord index) = coord := Function.update_eq_self index coord
  have lineDiff := (hasDerivAt_update coord index (coord index)).differentiableAt
  have along {scalar : Coords 6 → ℝ} (smooth : DifferentiableAt ℝ scalar coord) :
      HasDerivAt (fun arg => scalar (line arg)) (coordinateDeriv scalar coord index) (coord index) := by
    exact ((baseEq.symm ▸ smooth).comp (coord index) lineDiff).hasDerivAt
  let label := fun arg => line arg 1
  have ld : HasDerivAt label (if index = 1 then 1 else 0) (coord index) := by
    by_cases eqn : index = 1
    · subst index
      simpa [label, line] using hasDerivAt_id' (coord 1)
    · simpa [label, line, eqn, Function.update_of_ne (Ne.symm eqn)] using hasDerivAt_const (coord index) (coord 1)
  have insideLine : interior (beta (line (coord index))) (label (coord index)) := by simpa only [label,baseEq] using inside
  have dr := along_curve (field := field) (along betaDiff) ld insideLine (by simpa only [label,baseEq] using regular)
  have full := (along multDiff).mul dr
  change coordinateDeriv (fun pos => conversion data param mult pos * val pos) coord index =
    val coord * coordinateDeriv (conversion data param mult) coord index + conversion data param mult coord *
      (grad 0 * coordinateDeriv beta coord index + if index = 1 then grad 1 * Real.sin (beta coord) else 0)
  calc
    _ = _ := full.deriv
    _ = _ := by
      dsimp only [label, Pi.mul_apply, comp_apply]
      rw [baseEq]
      by_cases eqn : index = 1 <;> simp only [eqn, ite_true, ite_false, mul_one, mul_zero, add_zero, grad, val] <;> ring

end Cartan.FoldedRoundTracePullbackJet

import Cartan.Lib.FoldedBindingPolynomials
import Cartan.Lib.FoldedSliceFrame

noncomputable section

open Polynomial Finset
open scoped ContDiff

namespace Cartan.FoldedBindingTurn

open FoldedBindingPolynomials FoldedSlice

def factor (base : FoldedBase) (pos : ℝ × ℝ) :=
  ∑ band : Fin 16, (stretch secondScale pos.1)⁻¹ ^ (3*band.val+3) *
    radialRowAt firstScale (base.turn band) pos.1 * homogeneous band.val (turnPoly band.val).coeff pos

theorem turning_eq (base : FoldedBase) (radial arg : ℝ) :
    turning base radial arg = radial^3 * factor base (radial,radial^3*arg) := by
  unfold turning turnField factor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro band _
  dsimp only
  rw [homogeneous_eq, ← eval_eq_sum_range' (Nat.lt_succ_of_le (turnPoly_degree band.val)), turnPoly_eval]
  simp only [native, div_eq_mul_inv, mul_pow, pow_add]
  ring

theorem factor_smooth (base : FoldedBase) (pos : ℝ × ℝ) (nonneg : 0 ≤ pos.1) :
    ContDiffAt ℝ ∞ (factor base) pos := by
  have hn (scale : ℝ) (hp : 0 < scale) (hs : scale ≤ 1) : stretch scale pos.1 ≠ 0 := by
    unfold stretch; positivity
  have hs := hn secondScale (by norm_num [secondScale]) (by norm_num [secondScale])
  have hstretch : ContDiff ℝ ∞ (stretch secondScale) := by unfold stretch; fun_prop
  have hf := hn firstScale (by norm_num [firstScale]) (by norm_num [firstScale])
  have nativeSmooth : ContDiffAt ℝ ∞ (fun pair : ℝ × ℝ => native firstScale pair.1) pos := by
    unfold native; exact contDiffAt_fst.div (by unfold stretch; fun_prop) hf
  have hcheb := MovingSplineSpans.cheb_smooth
  have hh := homogeneous_smooth
  unfold factor radialRowAt
  fun_prop (disch := assumption)

def partialR (base : FoldedBase) (pos : ℝ × ℝ) := fderiv ℝ (factor base) pos (1,0)
def partialQ (base : FoldedBase) (pos : ℝ × ℝ) := fderiv ℝ (factor base) pos (0,1)

private theorem partials (base : FoldedBase) (radial arg : ℝ) (nonneg : 0 ≤ radial) :
    let pos := (radial,radial^3*arg)
    deriv (turning base radial) arg = radial^6 * partialQ base pos ∧
    deriv (fun val => turning base val arg) radial =
      radial^2 * (3 * factor base pos + radial * partialR base pos + 3 * pos.2 * partialQ base pos) := by
  let pos := (radial,radial^3*arg)
  let grad := fderiv ℝ (factor base) pos
  have hh : HasFDerivAt (factor base) grad pos := ((factor_smooth base pos nonneg).differentiableAt (by simp)).hasFDerivAt
  have hq : HasDerivAt (fun val => (radial,radial^3*val)) (0,radial^3) arg := by
    convert (hasDerivAt_const arg radial).prodMk ((hasDerivAt_id arg).const_mul (radial^3)) using 1 <;> simp
  have hr : HasDerivAt (fun val : ℝ => (val,val^3*arg)) (1,3*radial^2*arg) radial := by
    convert (hasDerivAt_id radial).prodMk (((hasDerivAt_id radial).pow 3).mul_const arg) using 1 <;> simp
  have decomp (dr dq : ℝ) : grad (dr,dq) = dr * partialR base pos + dq * partialQ base pos := by
    rw [show (dr,dq) = dr • ((1:ℝ), (0:ℝ)) + dq • ((0:ℝ),(1:ℝ)) by simp]
    rw [map_add, map_smul, map_smul]; rfl
  constructor
  · rw [show turning base radial = fun val => radial^3 * factor base (radial,radial^3*val) from funext (turning_eq base radial)]
    have calcDeriv := ((hh.comp_hasDerivAt (f := fun val => (radial,radial^3*val)) arg hq).const_mul (radial^3)).deriv
    change deriv (fun val => radial^3 * factor base (radial,radial^3*val)) arg = _ at calcDeriv
    rw [calcDeriv, decomp]; dsimp [pos]; ring
  · simp_rw [turning_eq]
    have calcDeriv := (((hasDerivAt_id radial).pow 3).mul (hh.comp_hasDerivAt (f := fun val => (val,val^3*arg)) radial hr)).deriv
    change deriv (fun val => val^3 * factor base (val,val^3*arg)) radial = _ at calcDeriv
    rw [calcDeriv, decomp]; dsimp [pos]; ring

def gainExt (base : FoldedBase) (pos : ℝ × ℝ) := (1 + pos.2 * (pos.1^3-pos.2) * factor base pos ^ 2)⁻¹

def tangentExt (base : FoldedBase) (pos : ℝ × ℝ) := 1 + gainExt base pos *
  (3*(pos.1^3-2*pos.2)*factor base pos + 6*pos.2*(pos.1^3-pos.2)*partialQ base pos)

def slopeFactor (base : FoldedBase) (pos : ℝ × ℝ) :=
  -2 * deriv (heightAt base) pos.1 * tangentExt base pos + heightAt base pos.1 * gainExt base pos *
    (9*pos.1^2*factor base pos + 6*(pos.1^3-pos.2)*partialR base pos)

theorem gains (base : FoldedBase) (radial arg : ℝ) :
    gain base radial arg = gainExt base (radial,radial^3*arg) := by
  simp only [gain, turning_eq, gainExt]; congr 1; ring

theorem tangents (base : FoldedBase) (radial arg : ℝ) (nonneg : 0 ≤ radial) :
    tangentAt base radial arg = tangentExt base (radial,radial^3*arg) := by
  rw [tangentAt, (partials base radial arg nonneg).1, gains, turning_eq, tangentExt]
  dsimp only; ring

theorem slopes (base : FoldedBase) (radial arg : ℝ) (nonneg : 0 ≤ radial) :
    slopeAt base radial arg = -3 * heightAt base radial + radial * slopeFactor base (radial,radial^3*arg) := by
  rw [slopeAt, tangents base radial arg nonneg, (partials base radial arg nonneg).2, gains,
    slopeFactor, tangentExt]
  dsimp only; ring

theorem smooth_fields (base : FoldedBase) :
    ContDiffAt ℝ ∞ (factor base) (0,0) ∧ ContDiffAt ℝ ∞ (gainExt base) (0,0) ∧
    ContDiffAt ℝ ∞ (tangentExt base) (0,0) ∧ ContDiffAt ℝ ∞ (slopeFactor base) (0,0) := by
  have hf := factor_smooth base (0,0) (by norm_num)
  have hp : ContDiffAt ℝ ∞ (fderiv ℝ (factor base)) (0,0) := hf.fderiv_right (by simp)
  have hr : ContDiffAt ℝ ∞ (partialR base) (0,0) := hp.clm_apply contDiffAt_const
  have hq : ContDiffAt ℝ ∞ (partialQ base) (0,0) := hp.clm_apply contDiffAt_const
  have hg : ContDiffAt ℝ ∞ (gainExt base) (0,0) := by unfold gainExt; fun_prop (disch := norm_num)
  have ht : ContDiffAt ℝ ∞ (tangentExt base) (0,0) := by unfold tangentExt; fun_prop
  have hh : ContDiffAt ℝ ∞ (heightAt base) 0 := row_at_zero _ (by norm_num [firstScale])
  have hd : ContDiffAt ℝ ∞ (deriv (heightAt base)) 0 := (hh.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  refine ⟨hf, hg, ht, ?_⟩
  unfold slopeFactor; fun_prop

end Cartan.FoldedBindingTurn

import Cartan.Lib.ParallelFiberScalars
import Cartan.Lib.AngularScalarAreaJet
import Cartan.Lib.CurveSecondDerivatives

noncomputable section

open Filter Topology
open scoped BigOperators ContDiff

namespace Cartan.ParallelFiber

open PhysicalDistanceMassForms

private abbrev ScalarJet := Variation.Jet

private theorem affine_jet (base speed : ℝ) : ScalarJet (fun time => base + time * speed) base speed 0 := by
  simpa using (Variation.Jet.const base).add (Variation.Jet.id.mul (Variation.Jet.const speed))

private theorem factor_jet {size : ℕ} (curv : Fin size → ℝ) (height speed : ℝ) (idx : Fin size)
    (regular : parallelFactor curv height idx ≠ 0) :
    let factor := parallelFactor curv height idx
    let logSpeed := rate curv height idx * speed
    ScalarJet (fun time => parallelFactor curv (height + time * speed) idx)
      factor (factor * logSpeed) (-factor * speed ^ 2) := by
  dsimp only
  let factor := parallelFactor curv height idx
  let velocity := -Real.sin height - curv idx * Real.cos height
  have arg : ScalarJet (fun time => time * speed) 0 speed 0 := by simpa using affine_jet 0 speed
  have rule := ((Variation.Jet.const factor).mul (Variation.Jet.cos.comp arg)).add
    ((Variation.Jet.const velocity).mul (Variation.Jet.sin.comp arg))
  have eqn : (fun time => parallelFactor curv (height + time * speed) idx) =ᶠ[𝓝 0]
      (fun time => factor * Real.cos (time * speed) + velocity * Real.sin (time * speed)) := by
    apply Eventually.of_forall; intro time
    simp only [factor, velocity, parallelFactor, Real.cos_add, Real.sin_add]; ring
  convert rule.congr eqn using 1 <;> simp [factor, velocity, rate, regular] <;> field_simp [regular] <;> ring

private theorem inverse_factor_jet {field : ℝ → ℝ} {factor logSpeed speed : ℝ}
    (given : ScalarJet field factor (factor * logSpeed) (-factor * speed ^ 2)) (regular : factor ≠ 0) :
    ScalarJet (fun time => (field time)⁻¹) (factor⁻¹) (-logSpeed / factor)
      ((speed ^ 2 + 2 * logSpeed ^ 2) / factor) := by
  have hn : field 0 ≠ 0 := given.val_eq.trans_ne regular
  let invField := fun time => (field time)⁻¹
  have hs : ContDiffAt ℝ 2 invField 0 := given.smooth.inv hn
  have hi := Variation.Jet.ofSmooth hs
  have hv : invField 0 = factor⁻¹ := by simp [invField, given.val_eq]
  have eqn : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 0] (fun time => field time * invField time) := by
    filter_upwards [given.smooth.continuousAt.eventually_ne hn] with time ht
    simp [invField, ht]
  have prod := (given.mul hi).congr eqn
  have first := prod.slope_eq.symm.trans (Variation.Jet.const 1).slope_eq
  have second := prod.accel_eq.symm.trans (Variation.Jet.const 1).accel_eq
  rw [hv] at first second
  field_simp [regular] at first second
  refine ⟨hs, hv, (eq_div_iff regular).2 ?_, (eq_div_iff regular).2 ?_⟩
  · linear_combination first
  · linear_combination second - 2 * logSpeed * first

private theorem sum_jets {index : Type*} (indices : Finset index) (fields : index → ℝ → ℝ)
    (values slopes accels : index → ℝ) (rules : ∀ idx, ScalarJet (fields idx) (values idx) (slopes idx) (accels idx)) :
    ScalarJet (fun time => ∑ idx ∈ indices, fields idx time) (∑ idx ∈ indices, values idx)
      (∑ idx ∈ indices, slopes idx) (∑ idx ∈ indices, accels idx) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa using Variation.Jet.const 0
  | insert idx indices fresh ih => simpa [fresh] using (rules idx).add ih

private theorem product_jets {index : Type*} (indices : Finset index) (fields : index → ℝ → ℝ)
    (factors logs : index → ℝ) (speed : ℝ) (rules : ∀ idx, ScalarJet (fields idx) (factors idx)
      (factors idx * logs idx) (-factors idx * speed ^ 2)) :
    let prod := ∏ idx ∈ indices, factors idx
    let total := ∑ idx ∈ indices, logs idx
    ScalarJet (fun time => ∏ idx ∈ indices, fields idx time) prod (prod * total)
      (prod * (total ^ 2 - ∑ idx ∈ indices, (speed ^ 2 + logs idx ^ 2))) := by
  classical
  dsimp only
  induction indices using Finset.induction_on with
  | empty => simpa using Variation.Jet.const 1
  | insert idx indices fresh ih =>
    simp only [Finset.sum_insert fresh, Finset.prod_insert fresh]
    convert (rules idx).mul ih using 1 <;> ring

private theorem area_smooth {size : ℕ} (curv : Fin size → ℝ) (point : Jet size)
    (regular : ∀ idx, parallelFactor curv point.1 idx ≠ 0) : ContDiffAt ℝ 2 (areaRatio curv) point := by
  have cfact (idx : Fin size) : ContDiffAt ℝ 2 (fun jet : Jet size => parallelFactor curv jet.1 idx) point :=
    contDiffAt_fst.cos.sub (contDiffAt_const.mul contDiffAt_fst.sin)
  have ccoord (idx : Fin size) : ContDiffAt ℝ 2 (fun jet : Jet size => jet.2 idx) point :=
    (contDiffAt_piLp_apply (i := idx) (y := point.2)).comp point contDiffAt_snd
  have hslope : ContDiffAt ℝ 2 (parallelSlopeSquare curv) point :=
    ContDiffAt.sum (fun idx _ => ((ccoord idx).div (cfact idx) (regular idx)).pow 2)
  have hp : 0 ≤ parallelSlopeSquare curv point := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (contDiffAt_prod (fun idx _ => cfact idx)).mul ((contDiffAt_const.add hslope).sqrt (by dsimp; linarith))

theorem hessian_formula {size : ℕ} (curv : Fin size → ℝ) (point dir : Jet size)
    (regular : ∀ idx, parallelFactor curv point.1 idx ≠ 0) :
    let weights := weight curv point.1
    let speeds := fun idx => rate curv point.1 idx * dir.1
    let total := ∑ idx, speeds idx
    let moving := moment weights speeds point.2.ofLp dir.2.ofLp
    let rest := correction weights speeds point.2.ofLp dir.2.ofLp dir.1
    let prod := jac curv point.1
    let areaRoot := root curv point
    iteratedFDeriv ℝ 2 (areaRatio curv) point ![dir, dir] =
      prod * areaRoot * (total ^ 2 - ∑ idx, (dir.1 ^ 2 + speeds idx ^ 2)) +
      (prod / areaRoot) * ((∑ idx, weights idx * dir.2 idx ^ 2) + rest + 2 * total * moving) -
      prod / areaRoot ^ 3 * moving ^ 2 := by
  intro weights speeds total moving rest prod areaRoot
  let factors := parallelFactor curv point.1
  let fields := fun (idx : Fin size) (time : ℝ) => parallelFactor curv (point.1 + time * dir.1) idx
  let slopes := fun (idx : Fin size) (time : ℝ) => point.2 idx + time * dir.2 idx
  have facRule := factor_jet curv point.1 dir.1
  have productRule := product_jets Finset.univ fields factors speeds dir.1 (fun idx => facRule idx (regular idx))
  have termRule (idx : Fin size) : ScalarJet (fun time => (slopes idx time / fields idx time)^2)
      (weights idx * point.2 idx ^ 2)
      (2 * (weights idx * (point.2 idx * dir.2 idx - speeds idx * point.2 idx ^ 2)))
      (2 * (weights idx * dir.2 idx ^ 2 + weights idx *
        ((dir.1 ^ 2 + 3 * speeds idx ^ 2) * point.2 idx ^ 2 - 4 * speeds idx * point.2 idx * dir.2 idx))) := by
    have invRule := inverse_factor_jet (facRule idx (regular idx)) (regular idx)
    have quotient := (affine_jet (point.2 idx) (dir.2 idx)).mul invRule
    convert quotient.mul quotient using 1 <;>
      first | (ext time; dsimp [slopes, fields]; ring) | (dsimp [weights, speeds, weight]; ring)
  have srule := sum_jets Finset.univ _ _ _ _ termRule
  have rrule : ScalarJet (fun time => 1 + ∑ idx, (slopes idx time / fields idx time)^2)
      (1 + parallelSlopeSquare curv point) (2 * moving)
      (2 * ((∑ idx, weights idx * dir.2 idx ^ 2) + rest)) := by
    convert (Variation.Jet.const 1).add srule using 1 <;>
      simp [slope_eq, weights, moving, rest, moment, correction, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have pos : 0 < 1 + parallelSlopeSquare curv point := by
    have : 0 ≤ parallelSlopeSquare curv point := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have full := productRule.mul (rrule.sqrt pos)
  have fullRule : ScalarJet (fun time : ℝ => areaRatio curv (point + time • dir)) _ _ _ := full
  have line := Calculus.line_second' (areaRatio curv) point dir (area_smooth curv point regular)
  have same : (fun time : ℝ => fderiv ℝ (areaRatio curv) (point + time • dir) dir) =ᶠ[𝓝 0]
      deriv (fun time : ℝ => areaRatio curv (point + time • dir)) := by
    filter_upwards [line.1] with time ht using ht.deriv.symm
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (areaRatio curv)) point dir dir = _
  rw [line.2.unique (fullRule.hasDerivAt_deriv.congr_of_eventuallyEq same)]
  change prod * (total ^ 2 - _) * areaRoot + 2 * (prod * total) * (2 * moving / (2 * areaRoot)) +
    prod * (2 * (_ + rest) / (2 * areaRoot) - (2 * moving)^2 / (4 * areaRoot^3)) = _
  have hn : areaRoot ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  field_simp [hn]; ring

end Cartan.ParallelFiber

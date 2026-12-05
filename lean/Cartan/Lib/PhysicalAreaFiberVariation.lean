import Cartan.Lib.PhysicalAreaFiberCalculus

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Cartan.PhysicalAreaFiberVariation

open PhysicalDistanceMassForms PhysicalAreaFiberCalculus

variable {size : ℕ}

abbrev Params (size : ℕ) := (Fin size → ℝ) × Jet size

def firstMap (pair : Params size) := fderiv ℝ (areaRatio pair.1) pair.2

def secondMap (pair : Params size) := fderiv ℝ (fderiv ℝ (areaRatio pair.1)) pair.2

theorem firstMap_smooth {pair : Params size}
    (regular : ∀ index, parallelFactor pair.1 pair.2.1 index ≠ 0) : ContDiffAt ℝ 2 firstMap pair := by
  have param : ContDiff ℝ ∞ (fun arg : Params size × Jet size => (arg.1.1, arg.2)) := by fun_prop
  have smooth := (ratio_joint_smooth regular).comp (pair, pair.2) param.contDiffAt
  exact ContDiffAt.fderiv (f := fun arg : Params size => areaRatio arg.1)
    (g := Prod.snd) smooth contDiffAt_snd (by norm_num)

theorem secondMap_continuousAt {pair : Params size}
    (regular : ∀ index, parallelFactor pair.1 pair.2.1 index ≠ 0) : ContinuousAt secondMap pair := by
  have param : ContDiff ℝ 2 (fun arg : Params size × Jet size => (arg.1.1, arg.2)) := by fun_prop
  have smooth := (firstMap_smooth regular).comp (pair, pair.2) param.contDiffAt
  exact (ContDiffAt.fderiv (f := fun arg : Params size => fderiv ℝ (areaRatio arg.1))
    (g := Prod.snd) smooth (contDiffAt_snd (n := 1)) (by norm_num)).continuousAt

theorem compact_bounds (size : ℕ) (radius : ℝ) : ∃ bound : ℝ, 0 ≤ bound ∧
    ∀ (curv : Fin size → ℝ) (jet : Jet size), (∀ index, |curv index| ≤ 67) →
      |jet.1| ≤ 1 / 100000 → ‖jet.2‖ ≤ radius →
      ‖areaRatio curv jet‖ ≤ bound ∧ ‖firstMap (curv, jet)‖ ≤ bound ∧ ‖secondMap (curv, jet)‖ ≤ bound := by
  let region : Set (Params size) := closedBall 0 67 ×ˢ
    (Icc (-(1 / 100000 : ℝ)) (1 / 100000) ×ˢ closedBall 0 radius)
  have compact : IsCompact region := (isCompact_closedBall ..).prod (isCompact_Icc.prod (isCompact_closedBall ..))
  have reg (pair : Params size) (hp : pair ∈ region) : ∀ i, parallelFactor pair.1 pair.2.1 i ≠ 0 := by
    have hc : ‖pair.1‖ ≤ 67 := by simpa using hp.1
    exact fun i => (parallelFactor_pos (fun i => (norm_le_pi_norm pair.1 i).trans hc) (abs_le.mpr hp.2.1) i).ne'
  obtain ⟨zeroBound, hz⟩ := compact.exists_bound_of_continuousOn (f := fun pair => areaRatio pair.1 pair.2)
    (fun pair hp => (ratio_joint_smooth (reg pair hp)).continuousAt.continuousWithinAt)
  obtain ⟨oneBound, ho⟩ := compact.exists_bound_of_continuousOn (f := firstMap)
    (fun pair hp => (firstMap_smooth (reg pair hp)).continuousAt.continuousWithinAt)
  obtain ⟨twoBound, ht⟩ := compact.exists_bound_of_continuousOn (f := secondMap)
    (fun pair hp => (secondMap_continuousAt (reg pair hp)).continuousWithinAt)
  refine ⟨max 0 (max zeroBound (max oneBound twoBound)), le_max_left .., fun curv jet hc hj hs => ?_⟩
  have hcurv : ‖curv‖ ≤ 67 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr hc
  have member : (curv, jet) ∈ region := ⟨by simpa using hcurv, abs_le.mp hj, by simpa using hs⟩
  exact ⟨(hz _ member).trans (by grind), (ho _ member).trans (by grind), (ht _ member).trans (by grind)⟩

theorem first_zero (curv : Fin size → ℝ) (direction : Jet size) :
    first curv 0 direction = -fiberTrace curv * direction.1 := by
  let fac (index : Fin size) (step : ℝ) := parallelFactor curv (step * direction.1) index
  have lin := (hasDerivAt_id (0 : ℝ)).mul_const direction.1
  have dFac (index : Fin size) : HasDerivAt (fac index) (-(curv index * direction.1)) 0 := by
    simpa [fac, parallelFactor, mul_assoc, Pi.sub_def] using lin.cos.sub (lin.sin.const_mul (curv index))
  have fac0 (index : Fin size) : fac index 0 = 1 := by simp [fac, parallelFactor]
  have dp : HasDerivAt (fun step => ∏ index, fac index step) (-fiberTrace curv * direction.1) 0 := by
    simpa [fac0, fiberTrace, Finset.sum_neg_distrib, Finset.sum_mul] using
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => dFac i)
  have ds (index : Fin size) : HasDerivAt (fun step : ℝ => (step * direction.2.ofLp index / fac index step) ^ 2) 0 0 := by
    simpa [fac0, Pi.pow_def, Pi.div_def] using (((hasDerivAt_id (0 : ℝ)).mul_const (direction.2.ofLp index)).div
      (dFac index) (by rw [fac0]; norm_num)).pow 2
  have dsum := HasDerivAt.fun_sum (u := Finset.univ) (fun index _ => ds index)
  have dr := (dsum.const_add (1 : ℝ)).sqrt (by simp)
  have result := dp.mul dr
  have line := first_line (curv := curv) (0 : Jet size) direction (step := 0) (by simp [parallelFactor])
  have d : HasDerivAt (fun step : ℝ => areaRatio curv (step • direction)) (-fiberTrace curv * direction.1) 0 := by
    simpa [areaRatio, parallelSlopeSquare, fac, parallelFactor, PiLp.smul_apply, smul_eq_mul, Pi.mul_def] using result
  exact (by simpa using line : HasDerivAt (fun step : ℝ => areaRatio curv (step • direction))
    (first curv 0 direction) 0).unique d

end Cartan.PhysicalAreaFiberVariation

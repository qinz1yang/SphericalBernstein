import Cartan.Lib.PhysicalDistanceMassForms

noncomputable section

open Set Real Metric
open scoped ContDiff

namespace Cartan.ShortParallelDensityCompactBounds

open PhysicalDistanceMassForms

variable {size : ℕ}

abbrev Data (size : ℕ) := (Fin size → ℝ) × Jet size

def first (arg : Data size) := fderiv ℝ (areaRatio arg.1) arg.2

def second (arg : Data size) := fderiv ℝ (fderiv ℝ (areaRatio arg.1)) arg.2

theorem smooth_joint {arg : Data size} (positive : ∀ slot, parallelFactor arg.1 arg.2.1 slot ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (@areaRatio size)) arg := by
  have factor (slot : Fin size) : ContDiff ℝ ∞ (fun data : Data size => parallelFactor data.1 data.2.1 slot) := by
    unfold parallelFactor; fun_prop
  have entry (slot : Fin size) : ContDiff ℝ ∞ (fun data : Data size => data.2.2.ofLp slot) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin size) slot).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have square : ContDiffAt ℝ ∞ (Function.uncurry (@parallelSlopeSquare size)) arg := by
    change ContDiffAt ℝ ∞ (fun data : Data size => ∑ slot : Fin size,
      (data.2.2.ofLp slot / parallelFactor data.1 data.2.1 slot) ^ 2) arg
    exact ContDiffAt.sum fun slot _ => (((entry slot).contDiffAt.div (factor slot).contDiffAt (positive slot)).pow 2)
  have nonneg : 0 ≤ parallelSlopeSquare arg.1 arg.2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact (contDiffAt_prod fun slot _ => (factor slot).contDiffAt).mul
    ((contDiffAt_const.add square).sqrt (show (1 : ℝ) + parallelSlopeSquare arg.1 arg.2 ≠ 0 by linarith))

theorem regular {arg : Data size} (curvature : ‖arg.1‖ ≤ 67) (short : |arg.2.1| ≤ 1 / 100000) :
    ContDiffAt ℝ ∞ (Function.uncurry (@areaRatio size)) arg := by
  apply smooth_joint
  intro slot
  have bound : |arg.1 slot| ≤ 67 := (norm_le_pi_norm arg.1 slot).trans curvature
  have prod := mul_le_mul bound (abs_sin_le_abs.trans short) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 67)
  rw [← abs_mul] at prod
  have ht := pow_le_pow_left₀ (abs_nonneg _) short 2
  rw [sq_abs] at ht
  unfold parallelFactor
  apply ne_of_gt
  linarith only [one_sub_sq_div_two_le_cos (x := arg.2.1), ht, (abs_le.mp prod).2]

private theorem partial_regular {arg : Data size} (smooth : ContDiffAt ℝ ∞ (Function.uncurry (@areaRatio size)) arg) :
    ContDiffAt ℝ 1 (@first size) arg ∧ ContinuousAt (@second size) arg := by
  let project := fun pair : Data size × Jet size => (pair.1.1, pair.2)
  have projection : ContDiff ℝ ∞ project := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have pull : ContDiffAt ℝ ∞ (fun pair : Data size × Jet size => areaRatio pair.1.1 pair.2) (arg, arg.2) :=
    smooth.comp (f := project) (arg, arg.2) projection.contDiffAt
  have firstReg : ContDiffAt ℝ 1 (@first size) arg := pull.fderiv contDiffAt_snd (by decide)
  have pullFirst : ContDiffAt ℝ 1 (fun pair : Data size × Jet size => fderiv ℝ (areaRatio pair.1.1) pair.2)
      (arg, arg.2) := firstReg.comp (f := project) (arg, arg.2) (projection.of_le (by simp)).contDiffAt
  exact ⟨firstReg, (pullFirst.fderiv (m := 0) contDiffAt_snd (by decide)).continuousAt⟩

theorem uniform_bounds (size : ℕ) (radius : ℝ) : ∃ bound : ℝ, 0 ≤ bound ∧ ∀ arg : Data size,
    ‖arg.1‖ ≤ 67 → |arg.2.1| ≤ 1 / 100000 → ‖arg.2‖ ≤ radius →
    ‖areaRatio arg.1 arg.2‖ ≤ bound ∧ ‖first arg‖ ≤ bound ∧ ‖second arg‖ ≤ bound := by
  let allowed : Set (Data size) := (closedBall 0 67 ×ˢ closedBall 0 radius) ∩ {arg | |arg.2.1| ≤ 1 / 100000}
  have compact : IsCompact allowed := ((isCompact_closedBall ..).prod (isCompact_closedBall ..)).inter_right
    (isClosed_le ((continuous_fst.comp continuous_snd).abs) continuous_const)
  let data := fun arg : Data size => (areaRatio arg.1 arg.2, first arg, second arg)
  have cont : ContinuousOn data allowed := by
    intro arg ha
    have reg := regular (arg := arg) (by simpa using ha.1.1) ha.2
    have rates := partial_regular reg
    exact (reg.continuousAt.prodMk (rates.1.continuousAt.prodMk rates.2)).continuousWithinAt
  obtain ⟨bound, estimate⟩ := compact.exists_bound_of_continuousOn (f := data) cont
  refine ⟨max 0 bound, le_max_left .., fun arg hcurv hshort hr => ?_⟩
  have member : arg ∈ allowed := ⟨⟨by simpa using hcurv, by simpa using hr⟩, hshort⟩
  have hh := (estimate arg member).trans (le_max_right 0 bound)
  simpa only [data, Prod.norm_def, max_le_iff] using hh

end Cartan.ShortParallelDensityCompactBounds

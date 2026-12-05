import Cartan.Lib.PhysicalDistanceMassForms

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.PhysicalAreaFiberCalculus

open PhysicalDistanceMassForms

variable {size : ℕ}

theorem curvature_entry_bound {curv : Fin size → ℝ} (bound : fiberPotential curv ≤ 4393)
    (index : Fin size) : |curv index| ≤ 67 := by
  have single := Finset.single_le_sum (f := fun slot => curv slot ^ 2)
    (fun slot _ => sq_nonneg _) (Finset.mem_univ index)
  unfold fiberPotential at bound
  nlinarith [sq_abs (curv index), Nat.cast_nonneg (α := ℝ) size]

theorem parallelFactor_pos {curv : Fin size → ℝ} {offset : ℝ}
    (bound : ∀ index, |curv index| ≤ 67) (short : |offset| ≤ 1 / 100000) (index : Fin size) :
    0 < parallelFactor curv offset index := by
  have low := Real.one_sub_sq_div_two_le_cos (x := offset)
  have sinle := (Real.abs_sin_le_abs (x := offset)).trans short
  have small := mul_le_mul (bound index) sinle (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 67)
  rw [← abs_mul] at small
  have hs := (abs_le.mp short)
  unfold parallelFactor
  nlinarith only [hs.1, hs.2, mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1),
    low, (le_abs_self _).trans small]

set_option maxHeartbeats 1200000 in
theorem ratio_joint_smooth {curv : Fin size → ℝ} {jet : Jet size}
    (regular : ∀ index, parallelFactor curv jet.1 index ≠ 0) :
    ContDiffAt ℝ ∞ (fun pair : (Fin size → ℝ) × Jet size => areaRatio pair.1 pair.2) (curv, jet) := by
  have factor (index : Fin size) : ContDiff ℝ ∞
      (fun pair : (Fin size → ℝ) × Jet size => parallelFactor pair.1 pair.2.1 index) := by
    have value : ContDiff ℝ ∞ (fun pair : (Fin size → ℝ) × Jet size => pair.2.1) :=
      contDiff_fst.comp contDiff_snd
    have entry : ContDiff ℝ ∞ (fun pair : (Fin size → ℝ) × Jet size => pair.1 index) :=
      (contDiff_apply ℝ ℝ index).comp contDiff_fst
    exact value.cos.sub (entry.mul value.sin)
  have component (index : Fin size) : ContDiff ℝ ∞ (fun pair : (Fin size → ℝ) × Jet size =>
      pair.2.2.ofLp index) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin size) index).contDiff.comp
        (contDiff_snd.comp contDiff_snd)
  have slope : ContDiffAt ℝ ∞ (fun pair : (Fin size → ℝ) × Jet size =>
      parallelSlopeSquare pair.1 pair.2) (curv, jet) := by
    unfold parallelSlopeSquare
    apply ContDiffAt.sum
    intro index _
    exact ((component index).contDiffAt.div (factor index).contDiffAt (regular index)).pow 2
  have pos : 0 < 1 + parallelSlopeSquare curv jet := by
    unfold parallelSlopeSquare
    positivity
  unfold areaRatio
  apply ContDiffAt.mul
  · exact contDiffAt_prod (fun index _ => (factor index).contDiffAt)
  · exact (contDiffAt_const.add slope).sqrt pos.ne'

theorem ratio_smooth {curv : Fin size → ℝ} {jet : Jet size}
    (regular : ∀ index, parallelFactor curv jet.1 index ≠ 0) :
    ContDiffAt ℝ ∞ (areaRatio curv) jet :=
  (ratio_joint_smooth regular).comp jet (contDiffAt_const.prodMk contDiffAt_id)

def first (curv : Fin size → ℝ) (jet direction : Jet size) : ℝ :=
  fderiv ℝ (areaRatio curv) jet direction

def second (curv : Fin size → ℝ) (jet left right : Jet size) : ℝ :=
  fderiv ℝ (fderiv ℝ (areaRatio curv)) jet left right

theorem second_symmetric {curv : Fin size → ℝ} {jet : Jet size}
    (regular : ∀ index, parallelFactor curv jet.1 index ≠ 0) (left right : Jet size) :
    second curv jet left right = second curv jet right left :=
  ((ratio_smooth regular).isSymmSndFDerivAt (by norm_num)).eq ..

theorem second_diagonal (curv : Fin size → ℝ) (jet direction : Jet size) :
    iteratedFDeriv ℝ 2 (areaRatio curv) jet ![direction, direction] =
      second curv jet direction direction := by rw [iteratedFDeriv_two_apply]; rfl

theorem first_line {curv : Fin size → ℝ} (base direction : Jet size) {step : ℝ}
    (regular : ∀ index, parallelFactor curv (base + step • direction).1 index ≠ 0) :
    HasDerivAt (fun scale : ℝ => areaRatio curv (base + scale • direction))
      (first curv (base + step • direction) direction) step := by
  have line : HasDerivAt (fun scale : ℝ => base + scale • direction) direction step := by
    simpa using ((hasDerivAt_id step).smul_const direction).const_add base
  exact ((ratio_smooth regular).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt step line

theorem second_line {curv : Fin size → ℝ} (height direction : Jet size) {step : ℝ}
    (regular : ∀ index, parallelFactor curv (step • height).1 index ≠ 0) :
    HasDerivAt (fun scale : ℝ => first curv (scale • height) direction)
      (second curv (step • height) height direction) step := by
  have deriv := ((ratio_smooth regular).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ direction).hasFDerivAt.comp _ deriv.hasFDerivAt).comp_hasDerivAt
    step (by simpa using (hasDerivAt_id step).smul_const height)

theorem averaged_coefficient {size : ℕ} {curv : Fin size → ℝ} (size_min : 8 ≤ size)
    (trace_small : |fiberTrace curv| ≤ 1 / 10 ^ 8) :
    15 / (2 * 1995) + fiberTrace curv ^ 2 / fiberPotential curv ≤ 1 / 256 := by
  have minV : 8 ≤ fiberPotential curv := by
    unfold fiberPotential
    exact (show (8 : ℝ) ≤ size by exact_mod_cast size_min).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have small : fiberTrace curv ^ 2 ≤ (1 / 10 ^ 8 : ℝ) ^ 2 := by
    rw [← sq_abs (fiberTrace curv)]
    gcongr
  have ratio : fiberTrace curv ^ 2 / fiberPotential curv ≤ (1 / 10 ^ 8 : ℝ) ^ 2 / 8 := by
    gcongr
  linarith

end Cartan.PhysicalAreaFiberCalculus

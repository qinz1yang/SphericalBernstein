import Cartan.Lib.PolarSectionBlocks
import Cartan.Lib.ReflectedAxialLift

noncomputable section

open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.AxialMeridianStretch

open Cartan.Round Cartan.Axial

abbrev Meridian := ℝ × Space 6

def blocks (left right : ℕ) : Space (left + right) ≃L[ℝ] Space left × Space right :=
  (Cartan.split left right).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

def meridian : Space 7 ≃L[ℝ] Meridian :=
  (blocks 6 1).trans (((ContinuousLinearEquiv.refl ℝ (Space 6)).prodCongr
    Cartan.lastCoord.toContinuousLinearEquiv).trans (ContinuousLinearEquiv.prodComm ℝ _ _))

theorem meridian_apply (point : Space 7) : meridian point = (axial point, horizontal point) := rfl

theorem meridian_reflection (point : Space 7) : meridian (axisReflection point) =
    (-(meridian point).1, (meridian point).2) := by
  apply Prod.ext
  · simp only [meridian_apply, axisReflection, axial, appendReal, WithLp.ofLp_toLp, Fin.snoc_last]
  · ext index
    simp [meridian_apply, axisReflection, horizontal, appendReal]

def reflection : Space 7 →L[ℝ] Space 7 := meridian.symm.toContinuousLinearMap.comp
  (((-(ContinuousLinearMap.fst ℝ ℝ (Space 6))).prod (ContinuousLinearMap.snd ℝ ℝ (Space 6))).comp
    meridian.toContinuousLinearMap)

theorem reflection_eq (point : Space 7) : reflection point = axisReflection point := by
  apply meridian.injective
  rw [meridian_reflection]
  simp [reflection]

def lengthFactor (factor radius : ℝ) := Real.sqrt (1 + (factor ^ 2 - 1) * radius ^ 2)

def stretch (factor : ℝ) (arg : Meridian) : Meridian :=
  (factor * arg.1 / lengthFactor factor arg.1, (lengthFactor factor arg.1)⁻¹ • arg.2)

def valid (factor radius : ℝ) := 0 < 1 + (factor ^ 2 - 1) * radius ^ 2

theorem valid_of_one_le {factor : ℝ} (hf : 1 ≤ factor) (radius : ℝ) : valid factor radius := by
  unfold valid
  have : 0 ≤ factor ^ 2 - 1 := by nlinarith
  positivity

theorem valid_open {factor : ℝ} : IsOpen {pos : Meridian | valid factor pos.1} :=
  isOpen_lt continuous_const (by fun_prop)

theorem stretch_smooth {factor : ℝ} {arg : Meridian} (hv : valid factor arg.1) :
    ContDiffAt ℝ ∞ (stretch factor) arg := by
  have pos : 0 < lengthFactor factor arg.1 := Real.sqrt_pos.mpr hv
  have sm : ContDiffAt ℝ ∞ (fun pos : Meridian => lengthFactor factor pos.1) arg := by
    unfold lengthFactor
    fun_prop (disch := exact hv.ne')
  exact ((contDiffAt_const.mul contDiffAt_fst).div sm pos.ne').prodMk ((sm.inv pos.ne').smul contDiffAt_snd)

theorem stretch_inverse_data {factor : ℝ} (hf : 0 < factor) {arg : Meridian} (hv : valid factor arg.1) :
    valid factor⁻¹ (stretch factor arg).1 ∧ stretch factor⁻¹ (stretch factor arg) = arg := by
  let len := lengthFactor factor arg.1
  have hl : 0 < len := Real.sqrt_pos.mpr hv
  have sq : len ^ 2 = 1 + (factor ^ 2 - 1) * arg.1 ^ 2 := Real.sq_sqrt hv.le
  have eq : 1 + (factor⁻¹ ^ 2 - 1) * (factor * arg.1 / len) ^ 2 = len⁻¹ ^ 2 := by
    field_simp [hf.ne', hl.ne']
    linear_combination sq
  have back : lengthFactor factor⁻¹ (stretch factor arg).1 = len⁻¹ := by
    change Real.sqrt (1 + (factor⁻¹ ^ 2 - 1) * (factor * arg.1 / len) ^ 2) = len⁻¹
    rw [eq, Real.sqrt_sq (inv_pos.mpr hl).le]
  refine ⟨?_, Prod.ext ?_ ?_⟩
  · change 0 < 1 + (factor⁻¹ ^ 2 - 1) * (factor * arg.1 / len) ^ 2
    rw [eq]; positivity
  · change factor⁻¹ * (factor * arg.1 / len) / lengthFactor _ _ = arg.1
    rw [back]; field_simp
  · change (lengthFactor _ _)⁻¹ • (len⁻¹ • arg.2) = arg.2
    rw [back, inv_inv, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]

theorem stretch_mirror (factor : ℝ) (arg : Meridian) : stretch factor (-arg.1, arg.2) =
    (-(stretch factor arg).1, (stretch factor arg).2) := by simp [stretch, lengthFactor, neg_div]

theorem stretch_unit {factor : ℝ} {arg : Meridian} (hv : valid factor arg.1)
    (hu : arg.1 ^ 2 + ‖arg.2‖ ^ 2 = 1) :
    (stretch factor arg).1 ^ 2 + ‖(stretch factor arg).2‖ ^ 2 = 1 := by
  have hl : 0 < lengthFactor factor arg.1 := Real.sqrt_pos.mpr hv
  have sq : lengthFactor factor arg.1 ^ 2 = _ := Real.sq_sqrt hv.le
  simp only [stretch, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, inv_pow]
  field_simp [hl.ne']
  nlinarith [sq]

theorem blocks_norm_sq {left right : ℕ} (pos : Space (left + right)) :
    ‖pos‖ ^ 2 = ‖(blocks left right pos).1‖ ^ 2 + ‖(blocks left right pos).2‖ ^ 2 := by
  conv_lhs => rw [← (Cartan.split left right).norm_map pos]
  simp only [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  rfl

theorem meridian_norm_sq (pos : Space 7) : ‖pos‖ ^ 2 = (meridian pos).1 ^ 2 + ‖(meridian pos).2‖ ^ 2 := by
  rw [blocks_norm_sq (left := 6) (right := 1)]
  change ‖(blocks 6 1 pos).1‖ ^ 2 + ‖(blocks 6 1 pos).2‖ ^ 2 =
    (Cartan.lastCoord (blocks 6 1 pos).2) ^ 2 + ‖(blocks 6 1 pos).1‖ ^ 2
  rw [← Cartan.lastCoord.norm_map (blocks 6 1 pos).2, Real.norm_eq_abs, sq_abs, add_comm]

def sectionMap {dim : ℕ} (direction : Space dim) (arg : Meridian) : Space (dim + 6) :=
  (blocks dim 6).symm (arg.1 • direction, arg.2)

theorem sectionMap_smooth {dim : ℕ} (direction : Space dim) : ContDiff ℝ ∞ (sectionMap direction) :=
  (blocks dim 6).symm.contDiff.comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd)

def factor (dim : ℕ) : ℝ := (Real.sqrt (parameter dim))⁻¹

theorem factor_data {dim : ℕ} (hd : 4 ≤ dim) : 1 ≤ factor dim ∧ (factor dim) ^ 2 = (parameter dim)⁻¹ := by
  have hd' : (4 : ℝ) ≤ dim := by exact_mod_cast hd
  have hp : 0 < parameter dim := div_pos (by norm_num) (by linarith)
  have hp' : parameter dim ≤ 1 := by unfold parameter; exact (div_le_one (by linarith)).mpr (by linarith)
  have hs : 0 < Real.sqrt (parameter dim) := Real.sqrt_pos.mpr hp
  refine ⟨(one_le_inv₀ hs).mpr (by simpa using Real.sqrt_le_sqrt hp'), ?_⟩
  rw [factor, inv_pow, Real.sq_sqrt hp.le]

theorem liftPoint_section {dim : ℕ} (hd : 4 ≤ dim) (point : Space 7) (direction : Space dim) :
    liftPoint (parameter dim) point direction = sectionMap direction (stretch (factor dim) (meridian point)) := by
  have heq : lengthFactor (factor dim) (axial point) = dilationLength (parameter dim) (axial point) := by
    simp [lengthFactor, dilationLength, (factor_data hd).2]
  apply (blocks dim 6).injective
  rw [sectionMap, ContinuousLinearEquiv.apply_symm_apply, liftPoint, map_smul]
  have hj {front : Space dim} {back : Space 6} : blocks dim 6 (join front back) = (front, back) :=
    congrArg WithLp.ofLp (Cartan.Polar.split_join_blocks front back)
  rw [hj]
  apply Prod.ext
  · change _ • ((_ / _) • direction) = _ • direction
    rw [smul_smul, meridian_apply]
    change _ = (factor dim * axial point / lengthFactor (factor dim) (axial point)) • direction
    rw [heq, factor]
    congr 1
    ring
  · simp [stretch, meridian_apply, heq]

end Cartan.AxialMeridianStretch

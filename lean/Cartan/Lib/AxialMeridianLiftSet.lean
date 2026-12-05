import Cartan.Lib.AxialMeridianStretch

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology

namespace Cartan.AxialMeridianLiftSet

open Cartan.Round Cartan.Axial Cartan.AxialMeridianStretch

def fold (dim : ℕ) (point : Space (dim + 6)) : Meridian :=
  (‖(blocks dim 6 point).1‖, (blocks dim 6 point).2)

theorem fold_continuous (dim : ℕ) : Continuous (fold dim) :=
  ((blocks dim 6).continuous.fst.norm).prodMk (blocks dim 6).continuous.snd

theorem fold_section {dim : ℕ} {direction : Space dim} (hu : ‖direction‖ = 1) (arg : Meridian) :
    fold dim (sectionMap direction arg) = (|arg.1|, arg.2) := by
  simp [fold, sectionMap, norm_smul, Real.norm_eq_abs, hu]

theorem folded_norm {dim : ℕ} (point : Space (dim + 6)) :
    ‖point‖ ^ 2 = (fold dim point).1 ^ 2 + ‖(fold dim point).2‖ ^ 2 := blocks_norm_sq point

def recover (dim : ℕ) (arg : Meridian) : Space 7 := meridian.symm (AxialMeridianStretch.stretch (factor dim)⁻¹ arg)

def forward (dim : ℕ) (point : Space 7) : Meridian := AxialMeridianStretch.stretch (factor dim) (meridian point)

theorem forward_smooth {dim : ℕ} (hd : 4 ≤ dim) : ContDiff ℝ ∞ (forward dim) :=
  contDiff_iff_contDiffAt.mpr fun point =>
    (stretch_smooth (valid_of_one_le (factor_data hd).1 _)).comp point meridian.contDiff.contDiffAt

theorem recover_smooth {dim : ℕ} {arg : Meridian} (hv : valid (factor dim)⁻¹ arg.1) :
    ContDiffAt ℝ ∞ (recover dim) arg := meridian.symm.contDiff.contDiffAt.comp arg (stretch_smooth hv)

theorem recover_mirror (dim : ℕ) (arg : Meridian) : recover dim (-arg.1, arg.2) =
    axisReflection (recover dim arg) := by
  apply meridian.injective
  rw [meridian_reflection]
  simp [recover, stretch_mirror]

theorem recover_forward {dim : ℕ} (hd : 4 ≤ dim) (point : Space 7) :
    recover dim (forward dim point) = point := by
  have positive := zero_lt_one.trans_le (factor_data hd).1
  rw [recover, forward, (stretch_inverse_data positive (valid_of_one_le (factor_data hd).1 _)).2,
    meridian.symm_apply_apply]

theorem forward_valid {dim : ℕ} (hd : 4 ≤ dim) (point : Space 7) :
    valid (factor dim)⁻¹ (forward dim point).1 :=
  (stretch_inverse_data (zero_lt_one.trans_le (factor_data hd).1) (valid_of_one_le (factor_data hd).1 _)).1

theorem forward_nonneg {dim : ℕ} (hd : 4 ≤ dim) {point : Space 7} (hp : 0 ≤ axial point) :
    0 ≤ (forward dim point).1 := div_nonneg (mul_nonneg (zero_le_one.trans (factor_data hd).1) hp) (Real.sqrt_nonneg _)

theorem forward_first_zero {dim : ℕ} (hd : 4 ≤ dim) {point : Space 7} (hz : (forward dim point).1 = 0) :
    axial point = 0 := by
  have hpos : 0 < lengthFactor (factor dim) (axial point) := Real.sqrt_pos.mpr (valid_of_one_le (factor_data hd).1 _)
  change factor dim * axial point / lengthFactor (factor dim) (axial point) = 0 at hz
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hpos.ne')).resolve_left
    (zero_lt_one.trans_le (factor_data hd).1).ne'

theorem fold_liftPoint {dim : ℕ} (hd : 4 ≤ dim) {point : Space 7} (hp : 0 ≤ axial point)
    {direction : Space dim} (hu : ‖direction‖ = 1) :
    fold dim (liftPoint (parameter dim) point direction) = forward dim point := by
  rw [liftPoint_section hd, fold_section hu]
  change (|(forward dim point).1|, (forward dim point).2) = forward dim point
  rw [abs_of_nonneg (forward_nonneg hd hp)]

theorem exists_section {dim : ℕ} (point : Space (dim + 6)) {fallback : Space dim} (hu : ‖fallback‖ = 1) :
    ∃ direction : Space dim, ‖direction‖ = 1 ∧ sectionMap direction (fold dim point) = point := by
  let front := (blocks dim 6 point).1
  suffices ∃ dir : Space dim, ‖dir‖ = 1 ∧ ‖front‖ • dir = front by
    obtain ⟨dir, hd, he⟩ := this
    refine ⟨dir, hd, (blocks dim 6).injective ?_⟩
    rw [sectionMap, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext he rfl
  by_cases hz : front = 0
  · exact ⟨fallback, hu, by simp [hz]⟩
  · have hn : 0 < ‖front‖ := norm_pos_iff.mpr hz
    refine ⟨‖front‖⁻¹ • front, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    · rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

theorem membership {dim : ℕ} (hd : 4 ≤ dim) {surface : Set (Cartan.Sphere 6)}
    {point : Space (dim + 6)} {fallback : Space dim} (hu : ‖fallback‖ = 1)
    (hv : valid (factor dim)⁻¹ (fold dim point).1) :
    point ∈ inSpace (lift dim surface) ↔ recover dim (fold dim point) ∈ inSpace surface := by
  constructor
  · rintro ⟨unit, ⟨src, hsrc, hn, dir, hdir, he⟩, rfl⟩
    simpa only [he, fold_liftPoint hd hn hdir, recover_forward hd] using hsrc
  · intro hsrc
    let src := recover dim (fold dim point)
    have positive := zero_lt_one.trans_le (factor_data hd).1
    have undo : forward dim src = fold dim point := by
      simpa [forward, src, recover] using (stretch_inverse_data (inv_pos.mpr positive) hv).2
    have nonsigned : 0 ≤ axial src := by
      change 0 ≤ (meridian src).1
      simp only [src, recover, ContinuousLinearEquiv.apply_symm_apply, AxialMeridianStretch.stretch]
      exact div_nonneg (mul_nonneg (inv_pos.mpr positive).le (norm_nonneg _)) (Real.sqrt_nonneg _)
    have unitSrc : ‖src‖ = 1 := by
      obtain ⟨unit, _, heq⟩ := hsrc
      change ‖recover dim (fold dim point)‖ = 1
      rw [← heq]
      exact mem_sphere_zero_iff_norm.mp unit.property
    have unitFwd := stretch_unit (factor := factor dim) (arg := meridian src)
      (valid_of_one_le (factor_data hd).1 _) (by rw [← meridian_norm_sq, unitSrc]; norm_num)
    change (forward dim src).1 ^ 2 + ‖(forward dim src).2‖ ^ 2 = 1 at unitFwd
    rw [undo, ← folded_norm] at unitFwd
    have unitPoint : ‖point‖ = 1 := by nlinarith [norm_nonneg point]
    obtain ⟨dir, hdir, he⟩ := exists_section point hu
    refine ⟨⟨point, mem_sphere_zero_iff_norm.mpr unitPoint⟩, ⟨src, hsrc, nonsigned, dir, hdir, ?_⟩, rfl⟩
    rw [liftPoint_section hd]
    change point = sectionMap dir (forward dim src)
    rw [undo, he]

end Cartan.AxialMeridianLiftSet

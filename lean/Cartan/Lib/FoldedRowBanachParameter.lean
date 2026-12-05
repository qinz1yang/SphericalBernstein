import Cartan.Lib.TriplePrimitiveRows
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.ClampedSplineSmoothing

noncomputable section

namespace Cartan.FoldedRowBanachParameter

open Set Filter Folded FoldedCenterPreparation TriplePrimitiveRows
open scoped Topology ContDiff

abbrev Parameter := Fin 96 → Input

def model (original : BandRows) (change : Parameter) : BandRows :=
  fun band value => original band value + kernel value (change band)

@[simp] theorem model_zero (original : BandRows) : model original 0 = original := by
  funext band value; simp [model]

theorem fitted_regular (data : MovingData) (param : ℝ) (band : Fin 96) {value : ℝ}
    (hv : value ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ 6 (fittedRows data param band) value := by
  let coeff := fun (index : Fin 525) => (fitControl data.profile band index param).re
  let extRow := fun arg => ∑ index : Fin 525, coeff index * ClampedSplineExtension.extension 511 13 index.val arg
  have hr : RelativeSixJetApproximation.Approximable (clampedKnot 512 14 / 2) (1 - clampedKnot 512 14 / 2) extRow :=
    RelativeSixJetApproximation.sum Finset.univ _ fun index _ => RelativeSixJetApproximation.const_mul _
      (ClampedSplineSmoothing.extension_approximable 511 index.val le_rfl)
  refine hr.1.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with arg ha
  exact Finset.sum_congr rfl fun index _ => by rw [ClampedSplineExtension.extension_eq index (Ioo_subset_Icc_self ha), mul_comm]

theorem represents_rows {data : MovingData} {param bound : ℝ} (hb : 0 < bound) {rows : BandRows}
    (caps : SmoothCapRows (fittedRows data param) rows) (close : SixJetClose (fittedRows data param) rows bound) :
    ∃ change : Parameter, ‖change‖ ≤ bound ∧ ∀ band value, value ∈ Icc (0 : ℝ) 1 →
      model (fittedRows data param) change band value = rows band value := by
  classical
  let original := fittedRows data param
  let collar := clampedKnot 512 14 / 2
  have hc : 0 < collar := by dsimp [collar]; linarith [(ClampedKnotGeometry.caps (index := 14) le_rfl (by decide)).1]
  let err := fun band : Fin 96 => (Ioo (0 : ℝ) 1).indicator (rows band - original band)
  have inGerm (band) {arg : ℝ} (hi : arg ∈ Ioo (0 : ℝ) 1) : err band =ᶠ[𝓝 arg] rows band - original band := by
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with x hx using indicator_of_mem hx _
  have capZero (band) (arg : ℝ) (harg : arg ≤ collar ∨ 1 - collar ≤ arg) : err band arg = 0 := by
    by_cases hi : arg ∈ Ioo (0 : ℝ) 1
    · rw [show err band arg = _ from indicator_of_mem hi _, Pi.sub_apply, (caps band).2 _ (Ioo_subset_Icc_self hi) harg, sub_self]
    · exact indicator_of_notMem hi _
  have outGerm (band) {arg : ℝ} (hi : arg ∉ Ioo (0 : ℝ) 1) : err band =ᶠ[𝓝 arg] 0 := by
    by_cases left : arg ≤ 0
    · filter_upwards [gt_mem_nhds (left.trans_lt hc)] with x hx using capZero band x (Or.inl hx.le)
    · have right : 1 ≤ arg := le_of_not_gt (fun h => hi ⟨lt_of_not_ge left, h⟩)
      filter_upwards [lt_mem_nhds (show 1 - collar < arg by linarith)] with x hx using capZero band x (Or.inr hx.le)
  have hs (band) : ContDiff ℝ 3 (err band) := by
    rw [contDiff_iff_contDiffAt]; intro arg
    by_cases hi : arg ∈ Ioo (0 : ℝ) 1
    · exact (((caps band).1.of_le (by simp)).contDiffAt.sub ((fitted_regular data param band hi).of_le (by decide))).congr_of_eventuallyEq (inGerm band hi)
    · exact contDiffAt_const.congr_of_eventuallyEq (outGerm band hi)
  have hbound (band arg) : ‖iteratedDeriv 3 (err band) arg‖ ≤ bound := by
    by_cases hi : arg ∈ Ioo (0 : ℝ) 1
    · rw [((inGerm band hi).iteratedDeriv 3).eq_of_nhds, iteratedDeriv_sub
        (((caps band).1.of_le (by simp)).contDiffAt) ((fitted_regular data param band hi).of_le (by decide))]
      exact (close band 3 (by decide) arg hi).le
    · rw [((outGerm band hi).iteratedDeriv 3).eq_of_nhds, iteratedDeriv_const_zero]; simpa using hb.le
  let change : Parameter := fun band => BoundedContinuousFunction.ofNormedAddCommGroup
    (iteratedDeriv 3 (err band)) ((hs band).continuous_iteratedDeriv 3 le_rfl) bound (hbound band)
  refine ⟨change, (pi_norm_le_iff_of_nonneg hb.le).2 (fun band => BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hb.le _), ?_⟩
  intro band value hv
  have he := represents (hs band) (outGerm band (arg := 0) (by simp)) (row := change band) rfl value
  change original band value + _ = _
  rw [he]
  by_cases hi : value ∈ Ioo (0 : ℝ) 1
  · rw [(inGerm band hi).eq_of_nhds, Pi.sub_apply]; ring
  · rw [(outGerm band hi).eq_of_nhds, Pi.zero_apply, add_zero]
    apply Eq.symm ((caps band).2 _ hv ?_)
    change value ≤ collar ∨ 1 - collar ≤ value
    rcases lt_or_ge 0 value with h | h
    · right; have := not_lt.mp (fun hl => hi ⟨h, hl⟩); linarith
    · exact Or.inl (h.trans hc.le)

end Cartan.FoldedRowBanachParameter

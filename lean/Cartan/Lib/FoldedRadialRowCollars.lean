import Cartan.Lib.FoldedRadialRowModel
import Cartan.Lib.ClampedKnotGeometry

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedRadialRowCollars

open Folded FoldedSquareTube FoldedCenterPreparation FoldedRadialRowModel

abbrev collar := clampedKnot 512 14 / 2

def InCap (radial : ℝ) : Prop :=
  native splineScale radial < collar ∨ 1 - collar < native splineScale radial

def middleRadials : Set ℝ := Icc (0 : ℝ) 1 ∩ native splineScale ⁻¹' Icc collar (1 - collar)

def middle : Set Source := middleRadials ×ˢ labels

private theorem denominator_pos {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) :
    0 < stretch splineScale radial := by
  have hp : 0 < splineScale := by norm_num [splineScale]
  have hlt : splineScale ≤ 1 := by norm_num [splineScale]
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg (sub_nonneg.mpr hlt) hr.1)

theorem native_closed_continuous {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (native splineScale) radial := by
  unfold native
  apply continuousAt_id.div _ (denominator_pos hr).ne'
  unfold stretch
  fun_prop

theorem native_closed_mem {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) :
    native splineScale radial ∈ Icc (0 : ℝ) 1 := by
  have hp := denominator_pos hr
  refine ⟨div_nonneg hr.1 hp.le, (div_le_one hp).mpr ?_⟩
  unfold stretch
  nlinarith [mul_nonneg (show 0 ≤ splineScale by norm_num [splineScale]) (sub_nonneg.mpr hr.2)]

theorem middle_compact : IsCompact middle := by
  have hc : ContinuousOn (native splineScale) (Icc (0 : ℝ) 1) :=
    fun _ hr => (native_closed_continuous hr).continuousWithinAt
  exact (isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc)
    inter_subset_left).prod isCompact_Icc

theorem middle_interior {radial : ℝ} (hr : radial ∈ middleRadials) : radial ∈ Ioo (0 : ℝ) 1 := by
  have hp : 0 < collar := by
    change 0 < clampedKnot 512 14 / 2
    linarith only [(ClampedKnotGeometry.caps (index := 14) (by decide) (by decide)).1]
  have hzero : native splineScale 0 = 0 := by simp [native]
  have hone : native splineScale 1 = 1 := by simp [native, stretch]
  obtain ⟨bounds, lo, hi⟩ := hr
  change collar ≤ native splineScale radial at lo
  change native splineScale radial ≤ 1 - collar at hi
  refine ⟨bounds.1.lt_of_ne ?_, bounds.2.lt_of_ne ?_⟩ <;> rintro rfl
  · rw [hzero] at lo
    linarith
  · rw [hone] at hi
    linarith

theorem middle_of_not_cap {radial label : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) (hl : label ∈ labels)
    (outside : ¬InCap radial) : (radial, label) ∈ middle :=
  ⟨⟨hr, le_of_not_gt (fun h => outside (Or.inl h)), le_of_not_gt (fun h => outside (Or.inr h))⟩, hl⟩

theorem cap_states_eq {original rows : BandRows} (caps : SmoothCapRows original rows)
    {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) (hc : InCap radial) (label : ℝ) :
    rowState rows radial label = rowState original radial label := by
  refine Prod.ext ?_ ?_
  · rfl
  funext band
  exact (caps band).2 _ (native_closed_mem hr) (hc.imp LT.lt.le LT.lt.le)

theorem cap_states_eventuallyEq {original rows : BandRows} (caps : SmoothCapRows original rows)
    {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) (hc : InCap radial) (label : ℝ) :
    (fun arg => rowState rows arg label) =ᶠ[𝓝[Icc (0 : ℝ) 1] radial] fun arg => rowState original arg label := by
  have hn := native_closed_continuous hr
  have neighborhood : ∀ᶠ arg in 𝓝 radial, InCap arg := by
    rcases hc with left | right
    · exact (hn.eventually_lt continuousAt_const left).mono fun _ h => Or.inl h
    · exact (continuousAt_const.eventually_lt hn right).mono fun _ h => Or.inr h
  filter_upwards [self_mem_nhdsWithin, neighborhood.filter_mono nhdsWithin_le_nhds] with arg mem cap
  exact cap_states_eq caps mem cap label

end Cartan.FoldedRadialRowCollars

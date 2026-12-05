import Cartan.Lib.FittedSquareDifferentials
import Cartan.Lib.FoldedRadialRowCollars

noncomputable section

open Set

namespace Cartan.FoldedSquareCapWindow

open Folded FoldedSquareTube FoldedRadialRowCollars FittedSquareModel FoldedSlice

theorem middle_window {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (decreasing : ∀ label ∈ labels, StrictAntiOn (fun radial => targetSq data param radial label) (Icc 0 1)) :
    ∃ low high : ℝ, 0 < low ∧ low < high ∧ high < 1 ∧
      ∀ site ∈ middle, targetSq data param site.1 site.2 ∈ Icc low high := by
  let value := fun site : ℝ × ℝ => level data param site.1 site.2
  have same {site : ℝ × ℝ} (mem : site ∈ middle) : value site = targetSq data param site.1 site.2 :=
    level_eq data param site.2 mem.1.1
  have continuous : ContinuousOn value middle := by
    intro site mem
    have interior := middle_interior mem.1
    have factor := (FittedSquareDifferentials.regular (point := site) tube ⟨interior.1, interior.2.le⟩).1
    exact ((continuousAt_const.sub continuousAt_fst).mul (factor.continuousAt.pow 2)).continuousWithinAt
  have bounds {site : ℝ × ℝ} (mem : site ∈ middle) : value site ∈ Ioo (0 : ℝ) 1 := by
    have interior := middle_interior mem.1
    have anti := decreasing site.2 mem.2
    rw [same mem]
    exact ⟨by simpa only [targetSq_one] using anti mem.1.1 (right_mem_Icc.mpr zero_le_one) interior.2,
      by simpa only [targetSq_zero] using anti (left_mem_Icc.mpr zero_le_one) mem.1.1 interior.1⟩
  by_cases populated : middle.Nonempty
  · obtain ⟨bottom, atBottom, minimum⟩ := middle_compact.exists_isMinOn populated continuous
    obtain ⟨top, atTop, maximum⟩ := middle_compact.exists_isMaxOn populated continuous
    have pos := (bounds atBottom).1
    have small := (bounds atTop).2
    have order := isMinOn_iff.mp minimum top atTop
    refine ⟨value bottom / 2, (1 + value top) / 2, by linarith, by linarith, by linarith, ?_⟩
    intro site mem
    rw [← same mem]
    exact ⟨by linarith [isMinOn_iff.mp minimum site mem], by linarith [isMaxOn_iff.mp maximum site mem]⟩
  · exact ⟨1/3, 2/3, by norm_num, by norm_num, by norm_num, fun site mem => (populated ⟨site, mem⟩).elim⟩

end Cartan.FoldedSquareCapWindow

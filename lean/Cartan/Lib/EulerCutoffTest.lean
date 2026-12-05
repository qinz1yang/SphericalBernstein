import Cartan.Lib.PhysicalSchauderVariation

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.EulerCutoffTest

open PhysicalSchauderAtlas PhysicalSchauderVariation

variable {dim amb : ℕ} {carrier : Set (Vec amb)} (patch : Patch dim amb carrier)

theorem localized_test (test : Vec amb → ℝ) (regular : ContDiff ℝ 2 test) :
    ∃ localTest : Vec dim → ℝ, ContDiff ℝ 2 localTest ∧ HasCompactSupport localTest ∧
      tsupport localTest ⊆ ball dim 2 ∧
      LiftsTest carrier patch.chart (ball dim 2) localTest (fun point => patch.cutoff point * test point) := by
  let bump : ContDiffBump (0 : Vec dim) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  let raw := fun point => patch.cutoff (patch.chart point) * test (patch.chart point)
  let localTest := fun point => bump point * raw point
  have small : tsupport (bump : Vec dim → ℝ) ⊆ ball dim 2 := by
    rw [bump.tsupport_eq]
    exact Metric.closedBall_subset_ball (by norm_num [bump])
  have incl : ball dim 2 ⊆ ball dim 3 := Metric.ball_subset_ball (by norm_num)
  refine ⟨localTest, contDiff_iff_contDiffAt.mpr ?_, bump.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans small, ?_, ?_⟩
  · intro point
    by_cases inside : point ∈ tsupport (bump : Vec dim → ℝ)
    · have chartReg := (patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds (incl (small inside)))).of_le
          (by decide : (2 : ℕ∞ω) ≤ 4)
      have cutoffReg := (patch.cutoffRegular.of_le (by decide : (2 : ℕ∞ω) ≤ 3)).contDiffAt.comp point chartReg
      exact bump.contDiffAt.mul (cutoffReg.mul (regular.contDiffAt.comp point chartReg))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp inside] with site hz
      change bump site * raw site = 0
      rw [show bump site = 0 from hz, zero_mul]
  · intro site hs
    change raw site = bump site * raw site
    by_cases hz : patch.cutoff (patch.chart site) = 0
    · simp [raw, hz]
    · have smallSite := patch.cutoffInside _ (subset_tsupport _ hz)
      rw [patch.leftInverse site (incl hs)] at smallSite
      rw [bump.one_of_mem_closedBall (Metric.ball_subset_closedBall smallSite), one_mul]
  · intro point hc outside
    change patch.cutoff point * test point = 0
    by_cases hz : patch.cutoff point = 0
    · rw [hz, zero_mul]
    · have support := subset_tsupport _ hz
      exact (outside ⟨_, Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) (patch.cutoffInside _ support),
        patch.recovers point hc support⟩).elim

end Cartan.EulerCutoffTest

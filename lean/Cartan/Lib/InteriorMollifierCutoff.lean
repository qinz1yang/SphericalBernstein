import Cartan.Lib.InteriorJetAveraging

noncomputable section

open Cartan.DivergenceJets Metric Set Filter
open scoped Topology ContDiff

namespace Cartan.InteriorMollifierCutoff

variable {dim : ℕ} {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  {center : Space dim} (cutoff : ContDiffBump center) (field : Space dim → Target)

def localized : Space dim → Target := (cutoff : Space dim → ℝ) • field

theorem compact_localized : HasCompactSupport (localized cutoff field) :=
  cutoff.hasCompactSupport.smul_right

theorem localized_agrees {point : Space dim} (inside : point ∈ ball center cutoff.rIn) :
    localized cutoff field =ᶠ[𝓝 point] field := by
  filter_upwards [cutoff.eventuallyEq_one_of_mem_ball inside] with other equality
  change cutoff other • field other = field other
  rw [show cutoff other = 1 from equality, one_smul]

theorem regular_localized {order : ℕ} {site : Set (Space dim)} (openSite : IsOpen site)
    (inside : closedBall center cutoff.rOut ⊆ site) (regular : ContDiffOn ℝ order field site) :
    ContDiff ℝ order (localized cutoff field) := by
  rw [contDiff_iff_contDiffAt]
  intro point
  by_cases member : point ∈ tsupport (cutoff : Space dim → ℝ)
  · rw [cutoff.tsupport_eq] at member
    exact cutoff.contDiffAt.smul (regular.contDiffAt (openSite.mem_nhds (inside member)))
  · apply (contDiffAt_const (c := (0 : Target))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp member] with other equality
    change cutoff other • field other = 0
    rw [show cutoff other = 0 from equality, zero_smul]

end Cartan.InteriorMollifierCutoff

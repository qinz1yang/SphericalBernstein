import Cartan.Spec.euler_patch_density_regular
import Cartan.Lib.PhysicalHessianFiberBlocks
import Cartan.Lib.EulerIteratedFiberRegularity

open scoped ContDiff

namespace Cartan.Proof

open DivergenceJets PhysicalSchauderAtlas PhysicalSchauderLinearJets PhysicalHessianFiberBlocks
  TransverseSlopeGramHessian

theorem euler_patch_density_regular : Cartan.Spec.euler_patch_density_regular := by
  intro dim center normal tube patch
  obtain ⟨normalReg, rank⟩ := physical_schauder_patch_ray_rank dim center normal tube patch
  let siteData := fun jet : Jet (dim + 4) => (chartData patch.chart (normal ∘ patch.chart) jet.1, jet.2)
  have dataReg (jet : Jet (dim + 4)) (member : jet ∈ openJets (dim + 4)) :
      ContDiffAt ℝ 2 siteData jet := by
    have atBase := Metric.isOpen_ball.mem_nhds member.1
    have chartReg := patch.regular.contDiffAt atBase
    have fieldReg := normalReg.contDiffAt atBase
    have reg : ContDiffAt ℝ 2 (chartData patch.chart (normal ∘ patch.chart)) jet.1 :=
      ((chartReg.of_le (by decide)).prodMk (fieldReg.of_le (by decide))).prodMk
        ((chartReg.fderiv_right (by decide)).prodMk (fieldReg.fderiv_right (by decide)))
    exact (reg.comp jet contDiffAt_fst).prodMk contDiffAt_snd
  have frameRank (jet : Jet (dim + 4)) (member : jet ∈ openJets (dim + 4)) :
      independent (rayFrame (siteData jet).1 jet.2.1) := by
    have atBase := Metric.isOpen_ball.mem_nhds member.1
    have horizontal := horizontal_derivative
      ((patch.regular.contDiffAt atBase).differentiableAt (by decide))
      ((normalReg.contDiffAt atBase).differentiableAt (by decide)) jet.2.1
    have fullRank := rank jet.1 member.1 jet.2.1 member.2.1
    unfold rankAt at fullRank
    simp only [Function.comp_apply] at horizontal
    rw [horizontal] at fullRank
    exact fullRank
  have fiberEq (point : Vec (dim + 4)) (inside : point ∈ ball (dim + 4) 3) :=
    density_fiber_eq (normal := normal)
      ((patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds inside)).differentiableAt (by decide))
      ((normalReg.contDiffAt (Metric.isOpen_ball.mem_nhds inside)).differentiableAt (by decide))
  constructor
  · intro jet member
    calc
      0 < modelDensity (siteData jet) := Real.sqrt_pos.mpr ((gram_posDef (frameRank jet member) jet.2.2).det_pos)
      _ = density patch.chart normal jet := (congrFun (fiberEq jet.1 member.1) jet.2).symm
  · intro order
    have regular : ContDiffOn ℝ 2 (fun jet : Jet (dim + 4) =>
        iteratedFDeriv ℝ order (fun fiber => modelDensity ((siteData jet).1, fiber)) (siteData jet).2)
        (openJets (dim + 4)) := by
      intro jet member
      have smooth := EulerIteratedFiberRegularity.iteratedFiber_contDiffAt
        (model_smooth (site := siteData jet) (frameRank jet member)) order
      exact ((smooth.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).comp (f := siteData) jet (dataReg jet member)).contDiffWithinAt
    apply regular.congr
    intro jet member
    rw [fiberEq jet.1 member.1]

end Cartan.Proof

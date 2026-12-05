import Cartan.Spec.cylinder_level_and_lift_charts
import Cartan.Lib.RoundSubmersionFiberPatch
import Cartan.Lib.CylinderLevelSubmersion
import Cartan.Lib.CylinderLiftSubmersion

open Set Filter
open scoped Topology ContDiff

namespace Cartan.Proof

open Cartan.Round Cartan.Cylinder

theorem cylinder_level_and_lift_charts : Cartan.Spec.cylinder_level_and_lift_charts := by
  intro dim _ _ domain equation opened smooth nonzero
  have size : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  have smoothNear {pos : Space 7} (hp : pos ∈ domain) :
      ∀ᶠ base in 𝓝 pos, ContDiffAt ℝ ∞ (levelConstraints equation) base := by
    filter_upwards [opened.mem_nhds hp] with base hb
    exact contDiffAt_levelConstraints (smooth.contDiffAt (opened.mem_nhds hb))
  have full {pos : Space 7} (hp : pos ∈ levels domain equation) :=
    levelConstraints_full (smooth.contDiffAt (opened.mem_nhds hp.1)) hp.2.2.1 (nonzero pos hp)
  constructor
  · intro pos hp
    exact patchAtSubmersionFiber (by rw [size]) (smoothNear hp.1) (levels_near_constraints opened hp) (full hp)
  · rintro _ ⟨pos, hp, direction, unit, rfl⟩
    let target := fiberSection direction pos
    change ∃ patch : Patch (dim + 4) (dim + 6), patch.At _ target
    have band : target ∈ liftBand dim := fiberSection_mem_band unit hp.2.1
    have proj : liftProjection dim target = pos := liftProjection_section unit hp.2.1
    have bandNear : ∀ᶠ nearby in 𝓝 target, nearby ∈ liftBand dim := (isOpen_liftBand dim).mem_nhds band
    have tends : Tendsto (liftProjection dim) (𝓝 target) (𝓝 pos) :=
      proj ▸ (contDiffAt_liftProjection band).continuousAt
    apply patchAtSubmersionFiber (constraint := levelConstraints equation ∘ liftProjection dim) (by rw [size])
    · filter_upwards [tends.eventually (smoothNear hp.1), bandNear] with nearby hs hb
      exact hs.comp nearby (contDiffAt_liftProjection hb)
    · filter_upwards [tends.eventually (levels_near_constraints opened hp), bandNear] with nearby he hb
      simpa only [Function.comp_apply, proj, liftedLevel_iff_projection hb] using he
    · have hs : ContDiffAt ℝ ∞ (levelConstraints equation) (liftProjection dim target) :=
        proj.symm ▸ (smoothNear hp.1).self_of_nhds
      rw [fderiv_comp _ (hs.differentiableAt (by simp)) ((contDiffAt_liftProjection band).differentiableAt (by simp)), proj]
      exact (full hp).comp (liftProjection_full_section unit hp.2.1)

end Cartan.Proof

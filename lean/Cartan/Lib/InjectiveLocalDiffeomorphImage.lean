import Mathlib

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace Cartan.InjectiveLocalDiffeomorphImage

theorem open_image_and_smooth_inverse
    {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    [Nonempty M] {src : ModelWithCorners ℝ E H} {dst : ModelWithCorners ℝ F G}
    {order : ℕ∞ω} {map : M → N} {domain : Set M} (domainOpen : IsOpen domain)
    (injective : InjOn map domain)
    (charts : ∀ point ∈ domain, IsLocalDiffeomorphAt src dst order map point) :
    IsOpen (map '' domain) ∧ ContMDiffOn dst src order (Function.invFunOn map domain) (map '' domain) := by
  have atImage (point : M) (member : point ∈ domain) :
      map '' domain ∈ 𝓝 (map point) ∧
      ContMDiffAt dst src order (Function.invFunOn map domain) (map point) := by
    have chart := charts point member
    have inside : ∀ᶠ target in 𝓝 (map point), chart.localInverse target ∈ domain := by
      apply chart.continuousAt_localInverse.preimage_mem_nhds
      rw [chart.localInverse_left_inv chart.localInverse_mem_target]
      exact domainOpen.mem_nhds member
    constructor
    · filter_upwards [inside, chart.localInverse_eventuallyEq_right] with target mem equal
      exact ⟨chart.localInverse target, mem, equal⟩
    · apply chart.contMDiffAt_localInverse.congr_of_eventuallyEq
      filter_upwards [inside, chart.localInverse_eventuallyEq_right] with target mem equal
      change map (chart.localInverse target) = target at equal
      exact (congrArg (Function.invFunOn map domain) equal.symm).trans
        (injective.leftInvOn_invFunOn mem)
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨point, member, rfl⟩
    exact (atImage point member).1
  · rintro _ ⟨point, member, rfl⟩
    exact (atImage point member).2.contMDiffWithinAt

end Cartan.InjectiveLocalDiffeomorphImage

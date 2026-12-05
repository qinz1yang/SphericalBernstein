import Cartan.Lib.SpherePointwiseChordRank
import Cartan.Lib.NormalTubeInverse

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.TimeFiberSmoothInverse

variable {Base Target : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base] [FiniteDimensional ℝ Base]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target] [FiniteDimensional ℝ Target]

def map (spatial : ℝ × Base → Target) (site : ℝ × Base) : ℝ × Target := (site.1, spatial site)

theorem smooth_inverse {spatial : ℝ × Base → Target} {fiber : Set Base} (fiberOpen : IsOpen fiber)
    (dimensions : Module.finrank ℝ (ℝ × Base) = Module.finrank ℝ (ℝ × Target))
    (smooth : ContDiffOn ℝ ∞ spatial (univ ×ˢ fiber))
    (estimate : ∀ time anchor, anchor ∈ fiber → ∃ bound : ℝ, ∀ other ∈ fiber,
      dist other anchor ≤ bound * dist (spatial (time,other)) (spatial (time,anchor))) :
    let domain := (univ : Set ℝ) ×ˢ fiber
    ∃ read : ℝ × Target → ℝ × Base, LeftInvOn read (map spatial) domain ∧
      IsOpen (map spatial '' domain) ∧ ContDiffOn ℝ ∞ read (map spatial '' domain) := by
  intro domain
  have opened : IsOpen domain := isOpen_univ.prod fiberOpen
  have unique : InjOn (map spatial) domain := by
    rintro ⟨time,anchor⟩ inside ⟨clock,other⟩ member equal
    have same : time = clock := congrArg Prod.fst equal
    subst clock
    obtain ⟨bound,control⟩ := estimate time anchor inside.2
    have cmp := control other member.2
    rw [show spatial (time,other) = spatial (time,anchor) from (congrArg Prod.snd equal).symm, dist_self, mul_zero] at cmp
    exact congrArg (Prod.mk time) (dist_le_zero.mp cmp).symm
  let read := invFunOn (map spatial) domain
  have left : LeftInvOn read (map spatial) domain := unique.leftInvOn_invFunOn
  refine ⟨read,left,NormalTube.contDiffOn_inverse_of_injOn opened (contDiffOn_fst.prodMk smooth) ?_ (fun _ hx => left hx)⟩
  rintro ⟨time,anchor⟩ member
  let site := (time,anchor)
  have ds := ((smooth.contDiffAt (opened.mem_nhds member)).differentiableAt (by simp)).hasFDerivAt
  have derivative := (hasFDerivAt_fst (𝕜 := ℝ) (p := site)).prodMk ds
  let linear := (ContinuousLinearMap.fst ℝ ℝ Base).prod (fderiv ℝ spatial site)
  have inclusion := hasFDerivAt_prodMk_right (𝕜 := ℝ) time anchor
  have partialDiff := ds.comp anchor inclusion
  obtain ⟨bound,control⟩ := estimate time anchor member.2
  have compare : ∀ᶠ other in 𝓝 anchor, dist (id other) (id anchor) ≤
      bound * dist ((spatial ∘ Prod.mk time) other) ((spatial ∘ Prod.mk time) anchor) :=
    eventually_of_mem (fiberOpen.mem_nhds member.2) control
  have rank : Injective linear := by
    apply (injective_iff_map_eq_zero linear).mpr
    rintro ⟨clock,velocity⟩ vanish
    have zero : clock = 0 := congrArg Prod.fst vanish
    subst clock
    have boundAt := SpherePointwiseChordRank.differential_bound differentiableAt_id partialDiff.differentiableAt compare velocity
    rw [fderiv_id,partialDiff.fderiv] at boundAt
    change ‖velocity‖ ≤ bound * ‖fderiv ℝ spatial site (0,velocity)‖ at boundAt
    rw [show fderiv ℝ spatial site (0,velocity) = 0 from congrArg Prod.snd vanish, norm_zero, mul_zero] at boundAt
    exact Prod.ext rfl (norm_le_zero_iff.mp boundAt)
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimensions (f := linear.toLinearMap)).mp rank
  exact ⟨(LinearEquiv.ofBijective linear.toLinearMap ⟨rank,onto⟩).toContinuousLinearEquiv, derivative⟩

end Cartan.TimeFiberSmoothInverse

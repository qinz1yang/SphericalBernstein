import Cartan.Lib.FoldedLocalMeridianPrescription
import Cartan.Lib.SignedSphericalVariation
import Cartan.Lib.RoundPatchLocalRetraction

noncomputable section

open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

namespace Cartan.RoundCompactSampleDeformation

open Round Polar

theorem extend {ambient : ℕ} {Index : Type*} (source : Index → Vec ambient)
    (target : ℝ → Index → Vec ambient) {support : Set (Vec ambient)} (closed : IsClosed support)
    (fixed : ∀ time index, source index ∉ support → target time index = source index)
    (localData : ∀ point ∈ support, ∀ time : ℝ, ∃ germ : ℝ × Vec ambient → Vec ambient,
      (∀ᶠ arg in 𝓝 (time, point), ContDiffAt ℝ ∞ germ arg) ∧
      ∀ᶠ arg in 𝓝 (time, point), ∀ index, source index = arg.2 → germ arg = target arg.1 index) :
    ∃ family : ℝ × Vec ambient → Vec ambient, ContDiff ℝ ∞ family ∧
      ∀ time index, family (time, source index) = target time index := by
  let allowed (arg : ℝ × Vec ambient) : Set (Vec ambient) := {value | ∀ index, source index = arg.2 → value = target arg.1 index}
  have convex (arg) : Convex ℝ (allowed arg) := by
    intro left hl right hr a b _ _ total index eqn
    rw [hl index eqn,hr index eqn,← add_smul,total,one_smul]
  obtain ⟨family, fits⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤)
    𝓘(ℝ, ℝ × Vec ambient) convex (by
      rintro ⟨time,point⟩
      by_cases member : point ∈ support
      · obtain ⟨germ, smooth, agrees⟩ := localData point member time
        obtain ⟨region, conditions, opened, inside⟩ := eventually_nhds_iff.mp (smooth.and agrees)
        exact ⟨region, opened.mem_nhds inside,germ, contMDiffOn_iff_contDiffOn.mpr
          (fun arg ha => (conditions arg ha).1.contDiffWithinAt), fun arg ha => (conditions arg ha).2⟩
      · refine ⟨Prod.snd ⁻¹' supportᶜ, (closed.isOpen_compl.preimage continuous_snd).mem_nhds member,
          Prod.snd, contMDiffOn_iff_contDiffOn.mpr contDiff_snd.contDiffOn, ?_⟩
        intro arg outside index eqn
        rw [← eqn]; exact (fixed _ index (eqn ▸ outside)).symm)
  exact ⟨family, contMDiff_iff_contDiff.mp family.contMDiff, fun time index => fits (time,source index) index rfl⟩

theorem signed {dim : ℕ} {Index : Type*} (surfaces : ℝ → Set (Sphere (dim+5)))
    (values : ℝ → Index → Vec (dim+6)) (images : ∀ time, inSpace (surfaces time) = closure (range (values time)))
    (symmetries : ∀ time, Invariant dim (surfaces time) ∧ sigma '' surfaces time = surfaces time)
    {support : Set (Vec (dim+6))} (compact : IsCompact support) (inside : support ⊆ inSpace (surfaces 0) ∩ regularBand dim)
    (fixed : ∀ time index, values 0 index ∉ support → values time index = values 0 index)
    (localData : ∀ point ∈ support, ∀ time : ℝ, ∃ germ : ℝ × Vec (dim+6) → Vec (dim+6),
      (∀ᶠ arg in 𝓝 (time, point), ContDiffAt ℝ ∞ germ arg) ∧
      ∀ᶠ arg in 𝓝 (time, point), ∀ index, values 0 index = arg.2 → germ arg = values arg.1 index) :
    ∃ family, SignedDeformation (surfaces 0) family ∧ variedSurface (surfaces 0) family = surfaces := by
  obtain ⟨family,smooth,agrees⟩ := extend (values 0) values compact.isClosed fixed localData
  let atTime := fun time (point : Vec (dim+6)) => family (time,point)
  have continuous (time) : Continuous (atTime time) := smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have compactBase : IsCompact (closure (range (values 0))) := by
    have sphere : IsCompact (Metric.sphere (0 : Vec (dim+6)) 1) := isCompact_sphere _ _
    apply sphere.of_isClosed_subset isClosed_closure
    rw [← images 0]; rintro _ ⟨point, _, rfl⟩; exact point.property
  have transports (time : ℝ) : atTime time '' inSpace (surfaces 0) = inSpace (surfaces time) := by
    rw [images 0, images time, image_closure_of_isCompact compactBase (continuous time).continuousOn, ← range_comp]
    exact congrArg (fun f : Index → Vec (dim+6) => closure (range f)) (funext (agrees time))
  have imageEq (time : ℝ) : variedSurface (surfaces 0) family time = surfaces time := by
    change Subtype.val ⁻¹' (atTime time '' inSpace (surfaces 0)) = surfaces time
    rw [transports]; exact preimage_image_eq _ Subtype.val_injective
  refine ⟨family, ⟨?_, ?_, support, compact, inside, 1, one_pos, ?_⟩, funext imageEq⟩
  · rw [images 0]
    apply closure_minimal (s := range (values 0)) (t := {p | atTime 0 p = p}) _ (isClosed_eq (continuous 0) continuous_id)
    rintro _ ⟨index,rfl⟩; exact agrees 0 index
  · intro point patch hp
    exact smooth.contDiffAt.comp (0,patch.base)
      (contDiffAt_fst.prodMk (hp.smoothAt.comp (f := Prod.snd) (0,patch.base) contDiffAt_snd))
  · intro time _
    refine ⟨?_, ?_, imageEq time ▸ (symmetries time).1, imageEq time ▸ (symmetries time).2⟩
    · intro point member
      obtain ⟨p, _, same⟩ := (transports time) ▸ (mem_image_of_mem (atTime time) member)
      change ‖atTime time point‖ = 1
      rw [← same]; exact mem_sphere_zero_iff_norm.mp p.property
    · rintro point ⟨member,outside⟩
      rw [images 0] at member
      have cover : range (values 0) ⊆ support ∪ {p | atTime time p = p} := by
        rintro _ ⟨index,rfl⟩
        by_cases hit : values 0 index ∈ support
        · exact Or.inl hit
        · exact Or.inr ((agrees time index).trans (fixed time index hit))
      exact (closure_minimal cover (compact.isClosed.union (isClosed_eq (continuous time) continuous_id)) member).resolve_left outside

end Cartan.RoundCompactSampleDeformation

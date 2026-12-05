import Cartan.Lib.PhysicalHolderRetraction
import Cartan.Lib.PhysicalDistanceSchauder

noncomputable section

open Set Manifold Function
open scoped Manifold ContDiff

namespace Cartan.PhysicalHolderCenterCutoff

open PhysicalDistanceSchauder PhysicalHolderRetraction

private instance dimensionFact (dim : ℕ) : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) := ⟨by simp⟩

theorem exists_cutoff_retraction {dim : ℕ} {center : PhysicalCenter} {normal}
    (tube : PhysicalSignedTube.SignedTube dim center normal) :
    ∃ (foot : Vec (dim + 6) → Vec (dim + 6)) (cut : Vec (dim + 6) → ℝ),
      ContDiff ℝ 4 foot ∧ ContDiff ℝ ∞ cut ∧ HasCompactSupport cut ∧
      MapsTo foot (support cut) (centerSet dim center) ∧
      (∀ point ∈ centerSet dim center, foot point = point ∧ cut point = 1) := by
  obtain ⟨param, embed, image_eq, _⟩ := tube.parametrization
  let embedMap : Sphere (dim + 4) → Vec (dim + 6) := Subtype.val ∘ param
  have reg : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 4 embedMap :=
    contMDiff_coe_sphere.comp embed.contMDiff
  have embedding : Topology.IsEmbedding embedMap := Topology.IsEmbedding.subtypeVal.comp embed.isEmbedding
  have inj (p : Sphere (dim + 4)) : Injective (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) embedMap p) := by
    rw [show embedMap = Subtype.val ∘ param from rfl, mfderiv_comp p
      ((contMDiff_coe_sphere (m := 4) (param p)).mdifferentiableAt (by decide))
      ((embed.contMDiff p).mdifferentiableAt (by decide))]
    exact (mfderiv_coe_sphere_injective _).comp (embed.isImmersion.mfderiv_injective (by decide) p)
  have hrange : range embedMap = centerSet dim center := by
    rw [show range embedMap = Subtype.val '' range param from range_comp .., image_eq]
    rfl
  have compact := isCompact_range reg.continuous
  choose collapse patch smooth fix opened member maps using
    (fun p => exists_smooth_local_collapse reg embedding p (inj p))
  obtain ⟨foot, domain, footReg, openDomain, included, mapped, fixed⟩ :=
    exists_smooth_neighborhood_retraction_near_compact compact (Subset.rfl : range embedMap ⊆ range embedMap)
      collapse patch smooth (fun i q ⟨p, hp⟩ => hp ▸ fix i p) opened maps
      (by rintro _ ⟨p, rfl⟩; exact mem_iUnion.mpr ⟨p, member p⟩)
  obtain ⟨box, hbox, contains, inside⟩ := exists_compact_between compact openDomain included
  obtain ⟨cut, cutReg, _, support_eq, cut_eq⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior compact.isClosed contains
  rw [← hrange]
  refine ⟨foot, cut, footReg, cutReg, ?_, ?_, fun point hp => ⟨fixed point hp, (cut_eq point).mp hp⟩⟩
  · exact hbox.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (support_eq ▸ interior_subset) hbox.isClosed)
  · rw [support_eq]
    exact mapped.mono_left (interior_subset.trans inside)

end Cartan.PhysicalHolderCenterCutoff

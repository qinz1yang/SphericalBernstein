import Cartan.Lib.RoundPatchFieldExtension
import Cartan.Lib.SphereRankFromAmbientRecovery
import Cartan.Lib.SphereAmbientGermDifferential
import Cartan.Lib.BoundarylessFullRankImmersion
import Cartan.Lib.RoundNormalTube

noncomputable section

open Set Filter Metric Manifold
open scoped ContDiff Topology Manifold

namespace Cartan.RegularImageCoordinates

open Round

theorem transport_patch {dim source target : ℕ} {carrier : Set (Vec source)} {image : Set (Vec target)}
    {forward : Vec source → Vec target} {back : Vec target → Vec source}
    (regular : ContDiff ℝ ∞ forward) (backReg : ContDiff ℝ 1 back)
    (maps : MapsTo forward carrier image) (returns : MapsTo back image carrier)
    (left : LeftInvOn back forward carrier) (right : RightInvOn back forward image)
    {patch : Patch dim source} {point : Vec source} (atPoint : patch.At carrier point) :
    (⟨forward ∘ patch.chart, patch.base⟩ : Patch dim target).At image (forward point) := by
  obtain ⟨location, domain, inside, opened, chartReg, rank, embedded, region, regionOpen, onto⟩ := atPoint
  have belongs (coord) (hc : coord ∈ domain) : patch.chart coord ∈ carrier :=
    (onto ▸ (mem_image_of_mem patch.chart hc) : patch.chart coord ∈ carrier ∩ region).1
  have same (coord) (hc : coord ∈ domain) : back ((forward ∘ patch.chart) coord) = patch.chart coord := left (belongs coord hc)
  refine ⟨congrArg forward location, domain, inside, opened, regular.comp_contDiffOn chartReg, ?_, ?_,
    back ⁻¹' region, regionOpen.preimage backReg.continuous, ?_⟩
  · intro coord member
    have near := opened.mem_nhds member
    have germ : back ∘ (forward ∘ patch.chart) =ᶠ[𝓝 coord] patch.chart := by
      filter_upwards [near] using same
    have composite := ((regular.comp_contDiffOn chartReg).contDiffAt near).differentiableAt (by simp)
    have chain := fderiv_comp coord (backReg.differentiable one_ne_zero _) composite
    rw [germ.fderiv_eq] at chain
    intro first second equal
    apply rank coord member
    rw [chain]
    exact congrArg (fderiv ℝ back ((forward ∘ patch.chart) coord)) equal
  · let chart := fun coord : domain => patch.chart coord
    have eqn : back ∘ (forward ∘ chart) = chart := funext fun coord => same _ coord.property
    apply Topology.IsEmbedding.of_comp (regular.continuous.comp embedded.continuous) backReg.continuous
    rwa [eqn]
  · ext value
    constructor
    · rintro ⟨coord, member, rfl⟩
      refine ⟨maps (belongs coord member), ?_⟩
      change back ((forward ∘ patch.chart) coord) ∈ region
      rw [same coord member]
      exact (onto ▸ (mem_image_of_mem patch.chart member) : patch.chart coord ∈ carrier ∩ region).2
    · rintro ⟨member, near⟩
      obtain ⟨coord, hc, equal⟩ : back value ∈ patch.chart '' domain := onto.symm ▸ ⟨returns member, near⟩
      exact ⟨coord, hc, (congrArg forward equal).trans (right member)⟩

theorem smooth_embedding {dim : ℕ} {endpoint : Sphere dim → Sphere (dim+1)}
    {forward : Vec (dim+1) → Vec (dim+2)} {back : Vec (dim+2) → Vec (dim+1)}
    (forwardReg : ContDiff ℝ 1 forward) (backReg : ContDiff ℝ ∞ back)
    (writes : ∀ source, forward source.val = (endpoint source).val)
    (reads : ∀ source, back (endpoint source).val = source.val)
    (imageReg : Regular dim (inSpace (range endpoint))) : Embedding (dim := dim) endpoint := by
  let carrier := inSpace (range endpoint)
  let unit := sphere (0 : Vec (dim+1)) 1
  have member (source : Sphere dim) : (endpoint source).val ∈ carrier := ⟨_, mem_range_self source, rfl⟩
  have fromImage {value} (inside : value ∈ carrier) : ∃ source, (endpoint source).val = value := by
    obtain ⟨_, ⟨source, rfl⟩, rfl⟩ := inside
    exact ⟨source, rfl⟩
  have backMaps : MapsTo back carrier unit := by
    intro value inside
    obtain ⟨source, rfl⟩ := fromImage inside
    rw [reads]; exact source.property
  have backLeft : LeftInvOn forward back carrier := by
    intro value inside
    obtain ⟨source, rfl⟩ := fromImage inside
    rw [reads, writes]
  have fMaps : MapsTo forward unit carrier := fun value inside => writes ⟨value, inside⟩ ▸ member ⟨value, inside⟩
  have fLeft : RightInvOn forward back unit := by
    intro value inside
    rw [show forward value = _ from writes ⟨value, inside⟩, reads]
  have endpointReg (source : Sphere dim) : ContMDiffAt (𝓡 dim) (𝓡 (dim+1)) ∞ endpoint source := by
    obtain ⟨patch, atPos⟩ := imageReg _ (member source)
    let changed : Patch dim (dim+1) := ⟨back ∘ patch.chart, patch.base⟩
    have changedAt : changed.At unit source.val := reads source ▸ transport_patch backReg forwardReg backMaps fMaps backLeft fLeft atPos
    obtain ⟨_, domain, inDomain, data⟩ := atPos
    have sends (coord) (inside : coord ∈ domain) : patch.chart coord ∈ carrier :=
      (data.2.2.2.2.choose_spec.2 ▸ (mem_image_of_mem patch.chart inside) : patch.chart coord ∈ carrier ∩ _).1
    have germ : forward ∘ changed.chart =ᶠ[𝓝 patch.base] patch.chart := by
      filter_upwards [data.1.mem_nhds inDomain] with coord h using backLeft (sends coord h)
    have smooth : ContDiffAt ℝ ∞ (forward ∘ changed.chart) changed.base :=
      (data.2.1.contDiffAt (data.1.mem_nhds inDomain)).congr_of_eventuallyEq germ
    obtain ⟨ambient, ambientReg, agree⟩ := PatchFieldExtension.exists_smooth_extension changedAt smooth
    have line : Tendsto (Subtype.val : Sphere dim → Vec (dim+1)) (𝓝 source) (𝓝[unit] source.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun foot => foot.property⟩
    apply SphereAmbientGermDifferential.smooth_from_coe
    apply (ambientReg.comp_contMDiffAt (f := Subtype.val) (contMDiff_coe_sphere (n := dim) source)).congr_of_eventuallyEq
    filter_upwards [agree.comp_tendsto line] with foot equal
    exact (writes foot).symm.trans equal.symm
  have injective : Function.Injective endpoint := fun _ _ eqn => Subtype.ext
    ((reads _).symm.trans ((congrArg (fun value : Sphere (dim+1) => back value.val) eqn).trans (reads _)))
  exact ⟨BoundarylessFullRankImmersion.isImmersion_of_injective_mfderiv (by simp) endpointReg (fun source =>
    SphereRankFromAmbientRecovery.injective_mfderiv reads source (endpointReg source) backReg.contDiffAt),
    (ContMDiff.continuous endpointReg).isClosedEmbedding injective |>.isEmbedding⟩

end Cartan.RegularImageCoordinates

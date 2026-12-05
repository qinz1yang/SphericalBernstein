import Cartan.Spec.cartan_coorientation_side_exchange
import Cartan.Lib.RoundSphereSimplyConnected
import Cartan.Lib.RoundBicollarLift
import Cartan.Lib.RoundBicollarComponents
import Cartan.Lib.RoundNormalBicollar
import Cartan.Lib.RoundReflectionInvolution

open Set Topology

namespace Cartan.Proof

private theorem image_in_opposite_domain {space : Type*} [TopologicalSpace space]
    {reflect : space → space} {first second : Set space} (hc : Continuous reflect)
    (hconn : IsConnected first) (hf : IsOpen first) (hs : IsOpen second)
    (hdis : Disjoint first second) (hsub : reflect '' first ⊆ first ∪ second)
    {point : space} (hp : point ∈ first) (hopp : reflect point ∈ second) :
    reflect '' first ⊆ second := by
  rcases (hconn.image reflect hc.continuousOn).isPreconnected.subset_or_subset hf hs hdis hsub with
    hsame | hother
  · exact False.elim (Set.disjoint_left.mp hdis (hsame ⟨point, hp, rfl⟩) hopp)
  · exact hother

theorem cartan_coorientation_side_exchange : Cartan.Spec.cartan_coorientation_side_exchange := by
  intro dim _ surface normal hclosed hconnected hpres hnormal hreverse
  letI : CompactSpace surface := isCompact_iff_compactSpace.mp hclosed.2.1
  letI : ConnectedSpace surface := isConnected_iff_connectedSpace.mp hconnected
  letI : SimplyConnectedSpace (Cartan.Sphere (dim + 5)) :=
    RoundTopology.simplyConnectedSpace_sphere_of_two_le (by omega)
  letI : LocallyPathConnectedSpace (Cartan.Sphere (dim + 5)) :=
    ChartedSpace.locallyPathConnectedSpace (Cartan.Vec (dim + 5)) _
  obtain ⟨shrink, collar, hzero, hodd, hemb, hcurve⟩ := Round.exists_normal_bicollar hclosed hnormal
  have hcenter (point : surface) : collar (point, 0) = point.val := by
    apply Subtype.ext
    rw [hcurve, hzero]
    simp [Round.normalArc]
  have hsurface : range (fun point => collar (point, 0)) = surface := by
    simpa only [hcenter] using (Subtype.range_coe (s := surface))
  obtain ⟨lift, harc, hfiber⟩ := RoundTopology.exists_bicollar_separating_function collar hemb
  obtain ⟨minus, plus, hmc, hpc, hmo, hpo, hdis, hcover, hmf, hpf, _, _, _, hneg, hpos⟩ :=
    RoundTopology.bicollar_complement_components_of_separating_function collar hemb lift harc hfiber
  rw [hsurface] at hcover hmf hpf
  have hmemb {point : Cartan.Sphere (dim + 5)} (hp : point ∈ surface) : sigma point ∈ surface :=
    hpres ▸ mem_image_of_mem sigma hp
  let surfaceMap : surface → surface := fun point => ⟨sigma point.val, hmemb point.property⟩
  have hflip (point : surface) (height : ℝ) :
      sigma (collar (point, height)) = collar (surfaceMap point, -height) := by
    apply Subtype.ext
    change reflection dim (collar (point, height)).val = (collar (surfaceMap point, -height)).val
    rw [hcurve, hcurve, hodd]
    change reflection dim (Round.normalArc point.val.val (normal point.val.val) (shrink height)) =
      Round.normalArc (reflection dim point.val.val) (normal (sigma point.val).val) (-(shrink height))
    rw [hreverse point.val point.property, ← Polar.reflection_eq_reflectVector]
    simp [Round.normalArc, map_add, map_smul]
  obtain ⟨foot, hfoot⟩ := hclosed.1
  let point : surface := ⟨foot, hfoot⟩
  let sample := collar (point, (1 : ℝ))
  have hsample : sample ∈ plus := hpos point 1 zero_lt_one
  have hsample' : sigma sample ∈ minus := hflip point 1 ▸ hneg (surfaceMap point) (-1) (by norm_num)
  have invol := Polar.sigma_involutive dim
  have hcont := Polar.continuous_sigma dim
  have hmap : MapsTo sigma (minus ∪ plus) (minus ∪ plus) := by
    rw [hcover]
    intro p hp hsp
    exact hp (invol p ▸ hmemb hsp)
  have hm : sigma '' minus ⊆ plus := image_in_opposite_domain hcont hmc hmo hpo hdis
    (by rintro _ ⟨p, hp, rfl⟩; exact hmap (Or.inl hp)) hsample' (by rwa [invol])
  have hp : sigma '' plus ⊆ minus := image_in_opposite_domain hcont hpc hpo hmo hdis.symm
    (by rw [union_comm plus minus]; rintro _ ⟨p, hp, rfl⟩; exact hmap (Or.inr hp)) hsample hsample'
  refine ⟨minus, plus, hmo, hpo, hmc, hpc, hdis, hcover, hmf, hpf, hm.antisymm ?_, hp.antisymm ?_⟩
  · intro p h
    exact ⟨sigma p, hp ⟨p, h, rfl⟩, invol p⟩
  · intro p h
    exact ⟨sigma p, hm ⟨p, h, rfl⟩, invol p⟩

end Cartan.Proof

import Cartan.Lib.RoundBicollarLift
import Cartan.Lib.RoundBicollarComponents
import Cartan.Lib.RoundSphereSimplyConnected
import Cartan.Lib.RoundReflectionInvolution

open Set Topology

namespace Cartan.RoundReversedGraphCollar

private theorem image_subset_opposite {space : Type*} [TopologicalSpace space]
    {reflect : space → space} {first second : Set space} (cont : Continuous reflect)
    (conn : IsConnected first) (leftOpen : IsOpen first) (rightOpen : IsOpen second)
    (apart : Disjoint first second) (maps : reflect '' first ⊆ first ∪ second)
    {point : space} (member : point ∈ first) (opposite : reflect point ∈ second) :
    reflect '' first ⊆ second := by
  rcases (conn.image reflect cont.continuousOn).isPreconnected.subset_or_subset leftOpen rightOpen apart maps with
    same | other
  · exact False.elim (Set.disjoint_left.mp apart (same ⟨point, member, rfl⟩) opposite)
  · exact other

theorem exchanges_of_bicollar {dim : ℕ} {foot : Type*} [TopologicalSpace foot]
    [T2Space foot] [CompactSpace foot] [ConnectedSpace foot]
    (collar : foot × ℝ → Sphere (dim + 5)) (embedding : IsOpenEmbedding collar)
    (reverses : ∀ base time, ∃ other, sigma (collar (base, time)) = collar (other, -time)) :
    exchangesSides (range (fun base => collar (base, 0))) := by
  let : SimplyConnectedSpace (Sphere (dim + 5)) := RoundTopology.simplyConnectedSpace_sphere_of_two_le (by omega)
  let : LocallyPathConnectedSpace (Sphere (dim + 5)) := ChartedSpace.locallyPathConnectedSpace (Vec (dim + 5)) _
  obtain ⟨lift, arc, fiber⟩ := RoundTopology.exists_bicollar_separating_function collar embedding
  obtain ⟨minus, plus, minusConn, plusConn, minusOpen, plusOpen, apart, cover, minusFront, plusFront,
    _, _, _, negative, positive⟩ :=
    RoundTopology.bicollar_complement_components_of_separating_function collar embedding lift arc fiber
  have preserved : MapsTo sigma (range (fun base => collar (base, 0))) (range (fun base => collar (base, 0))) := by
    rintro _ ⟨base, rfl⟩
    obtain ⟨other, equal⟩ := reverses base 0
    exact ⟨other, by simpa using equal.symm⟩
  have invol := Polar.sigma_involutive dim
  have maps : MapsTo sigma (minus ∪ plus) (minus ∪ plus) := by
    rw [cover]
    intro point member hit
    exact member (invol point ▸ preserved hit)
  let base : foot := Classical.arbitrary foot
  let point := collar (base, (1 : ℝ))
  have member : point ∈ plus := positive base 1 zero_lt_one
  obtain ⟨other, equal⟩ := reverses base 1
  have opposite : sigma point ∈ minus := equal ▸ negative other (-1) (by norm_num)
  have cont := Polar.continuous_sigma dim
  have leftMap : sigma '' minus ⊆ plus := image_subset_opposite cont minusConn minusOpen plusOpen apart
    (by rintro _ ⟨arg, harg, rfl⟩; exact maps (Or.inl harg)) opposite (by rwa [invol])
  have rightMap : sigma '' plus ⊆ minus := image_subset_opposite cont plusConn plusOpen minusOpen apart.symm
    (by rw [union_comm plus minus]; rintro _ ⟨arg, harg, rfl⟩; exact maps (Or.inr harg)) member opposite
  refine ⟨minus, plus, minusOpen, plusOpen, minusConn, plusConn, apart, cover, minusFront, plusFront,
    leftMap.antisymm ?_, rightMap.antisymm ?_⟩
  · intro arg harg
    exact ⟨sigma arg, rightMap ⟨arg, harg, rfl⟩, invol arg⟩
  · intro arg harg
    exact ⟨sigma arg, leftMap ⟨arg, harg, rfl⟩, invol arg⟩

end Cartan.RoundReversedGraphCollar

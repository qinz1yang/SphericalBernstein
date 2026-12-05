import Cartan.Lib.RoundDenseNormalTrace
import Cartan.Lib.RoundPatchNormalLine

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedEndpointDenseTrace

open Round

theorem minimal_of_dense_tests {dim : ℕ} {surface : Set (Sphere (dim + 1))} {sample : Set (Space (dim + 2))}
    (inside : sample ⊆ inSpace surface) (dense : inSpace surface ⊆ closure sample)
    (test : ∀ point ∈ sample, ∀ patch : Patch dim (dim + 2), patch.At (inSpace surface) point →
      ∀ normal, NormalAt patch normal → mean patch.chart patch.base normal = 0) :
    Minimal dim (inSpace surface) := by
  intro point patch atPoint normal normalAt
  have unit (vec : Space (dim+2)) (member : vec ∈ inSpace surface) : ‖vec‖ = 1 := by
    obtain ⟨target, _, rfl⟩ := member
    exact mem_sphere_zero_iff_norm.mp target.property
  apply RoundDenseNormalTrace.mean_zero_of_frequently_normal atPoint.smoothAt atPoint.derivative_injective
    (atPoint.locally_mem.mono fun _ => unit _) _ normal normalAt
  have member : point ∈ inSpace surface := atPoint.1 ▸ atPoint.locally_mem.self_of_nhds
  have often : ∃ᶠ target in 𝓝[inSpace surface] point, target ∈ sample :=
    frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp (dense member)).mono fun _ hs => ⟨hs, inside hs⟩)
  obtain ⟨inverse, base, regular, retract⟩ := atPoint.coordinateRetraction
  have limit : Tendsto inverse (𝓝[inSpace surface] point) (𝓝 patch.base) :=
    base ▸ regular.continuousAt.continuousWithinAt
  have seen : ∃ᶠ coord in 𝓝 patch.base, patch.chart coord ∈ sample := limit.frequently
    ((often.and_eventually retract).mono fun _ ht => ht.2.symm ▸ ht.1)
  obtain ⟨_, domain, hb, param⟩ := atPoint
  apply (seen.and_eventually (param.1.mem_nhds hb)).mono
  rintro coord ⟨hit, inDomain⟩
  let current : Patch dim (dim+2) := ⟨patch.chart, coord⟩
  have localPatch : current.At (inSpace surface) (patch.chart coord) := ⟨rfl, domain, inDomain, param⟩
  have currentNormal := RoundPatchNormalLine.patchNormal_at unit localPatch
  exact ⟨_, currentNormal, test _ hit current localPatch _ currentNormal⟩

end Cartan.FoldedEndpointDenseTrace

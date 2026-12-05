import Cartan.Lib.CylinderLiftDefining
import Cartan.Lib.RoundPatchLocalRetraction

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.OuterGraphAxialDensity

open Round Cylinder

theorem dense_on_regular {dim : ℕ} (large : 6 < dim + 4) {surface : Set (Sphere (dim + 5))}
    (regular : Regular (dim + 4) (inSpace surface)) {point : Sphere (dim + 5)} (member : point ∈ surface) :
    point ∈ closure {other ∈ surface | axialPart dim other.val ≠ 0} := by
  rw [Metric.mem_closure_iff]
  intro radius positive
  by_contra missing
  obtain ⟨patch, here⟩ := regular point.val ⟨point, member, rfl⟩
  have smooth := here.smoothAt
  obtain ⟨atPoint, domain, atBase, opened, _, rank, _, region, _, chartImage⟩ := here
  have near : ∀ᶠ coord in 𝓝 patch.base, patch.chart coord ∈ Metric.ball point.val radius := by
    rw [← atPoint]
    exact smooth.continuousAt (Metric.ball_mem_nhds _ positive)
  have vanish : (axialPartL dim) ∘ patch.chart =ᶠ[𝓝 patch.base] fun _ => 0 := by
    filter_upwards [opened.mem_nhds atBase, near] with coord inside close
    have hit : patch.chart coord ∈ inSpace surface ∩ region := chartImage ▸ mem_image_of_mem _ inside
    obtain ⟨other, onSurface, value⟩ := hit.1
    change axialPart dim (patch.chart coord) = 0
    rw [← value]
    by_contra nz
    apply missing
    refine ⟨other, ⟨onSurface, nz⟩, ?_⟩
    change dist point.val other.val < radius
    rw [dist_comm, value]
    exact close
  let derivative := fderiv ℝ patch.chart patch.base
  have zero : (axialPartL dim).comp derivative = 0 := by
    have eqn := vanish.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp patch.base (axialPartL dim).differentiableAt (smooth.differentiableAt (by simp)),
      ContinuousLinearMap.fderiv] at eqn
    simpa using eqn
  have front (vec : Vec (dim + 4)) : axialPart dim (derivative vec) = 0 :=
    DFunLike.congr_fun zero vec
  have inj : Injective ((nonaxialL dim).comp derivative) := by
    intro left right equal
    apply rank patch.base atBase
    change derivative left = derivative right
    rw [← join_axialPart_nonaxial' (derivative left), ← join_axialPart_nonaxial' (derivative right),
      front, front]
    exact congrArg (join (0 : Vec dim)) equal
  have bound := LinearMap.finrank_le_finrank_of_injective (f := ((nonaxialL dim).comp derivative).toLinearMap) inj
  simp only [finrank_euclideanSpace_fin] at bound
  exact large.not_ge bound

end Cartan.OuterGraphAxialDensity

import Cartan.Lib.PhysicalMeridianRayRank

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.PhysicalChamberRayGraphRank

open PhysicalChamberForms PhysicalDistanceHomotopy PhysicalMeridianRayData PhysicalChamberJets

theorem graph_regular {dim : ℕ} {center : PhysicalCenter} (data : ChamberRay dim center)
    {height : Height dim} (smooth : ContDiff ℝ 2 height) {site : ℝ × ℝ} (member : site ∈ chamber)
    (short : |height (data.sample site)| ≤ 1 / 1024) :
    ContDiffAt ℝ 2 (Function.uncurry (displacedSection dim center height)) site ∧
      LinearIndependent ℝ (fun index : Fin 2 => derivAxis index (displacedSection dim center height) site.1 site.2) := by
  let lift := fun next : ℝ × ℝ => (next, height (data.sample next))
  have liftReg : ContDiff ℝ 2 lift := contDiff_id.prodMk (smooth.comp data.sample_smooth)
  have agrees : Function.uncurry (displacedSection dim center height) =ᶠ[𝓝 site] data.ray ∘ lift := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with next inside
    change Round.normalPoint _ _ (height _) = data.ray (next, height (data.sample next))
    rw [data.ray_eq next inside, data.sample_eq next inside]
  have sampled := ((smooth.comp data.sample_smooth).differentiable (by decide) site).hasFDerivAt
  have lifted := (hasFDerivAt_id site).prodMk sampled
  have actual := (((data.ray_smooth.differentiable (by decide) (lift site)).hasFDerivAt).comp site lifted).congr_of_eventuallyEq agrees
  refine ⟨(data.ray_smooth.comp liftReg).contDiffAt.congr_of_eventuallyEq agrees, ?_⟩
  simp_rw [axis_eq_fderiv (pair := site) actual.differentiableAt]
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent, PhysicalChamberAreaBlade.det_ne_zero_iff, actual.fderiv]
  apply Function.Injective.comp (data.ray_rank site member _ short)
  exact fun _ _ same => congrArg Prod.fst same

end Cartan.PhysicalChamberRayGraphRank

import Cartan.Spec.physical_slab_graph_closed_charts
import Cartan.Lib.ShortTubeSourceGraph
import Cartan.Lib.CompactSphereImmersionCharts

noncomputable section

open Set Manifold
open scoped ContDiff Manifold

namespace Cartan.Proof

open PhysicalSignedTube PhysicalChordGauge ShortTubeSourceGraph

theorem physical_slab_graph_closed_charts : Cartan.Spec.physical_slab_graph_closed_charts := by
  intro dim center normal height rows tube regular small
  obtain ⟨data⟩ := exists_data tube
  let scalar := fun foot : Source dim => height (data.base foot).val
  let lift := fun foot : Source dim => (foot, scalar foot)
  have scalarRegular : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, ℝ) 2 scalar :=
    regular.contMDiff.comp data.baseSmooth
  have liftRegular : ContMDiff (𝓡 (dim + 4)) (model dim) 2 lift := contMDiff_id.prodMk scalarRegular
  have placedRegular : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Ambient dim) 2 (placed data height) :=
    data.raySmooth.comp liftRegular
  have dimension : 2 * halfDim dim = dim + 4 := by rcases rows with rfl | rfl <;> decide
  unfold ClosedCharts graphSet
  rw [graph_range data tube, dimension]
  refine ⟨isCompact_range placedRegular.continuous,
    CompactSphereImmersionCharts.range_submanifold placedRegular (placed_injective data small) ?_⟩
  intro foot
  change Function.Injective (mfderiv _ _ (rayMap data.base normal ∘ lift) foot)
  rw [mfderiv_comp foot (data.raySmooth.mdifferentiableAt (by decide))
    (liftRegular.mdifferentiableAt (by decide))]
  apply (data.rayRank _ (slab_mem data small foot)).comp
  change Function.Injective (mfderiv _ _ (fun point => (id point, scalar point)) foot)
  rw [mfderiv_prodMk mdifferentiableAt_id (scalarRegular.mdifferentiableAt (by decide)), mfderiv_id]
  intro first second equal
  exact congrArg Prod.fst equal

end Cartan.Proof

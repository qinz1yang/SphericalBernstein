import Mathlib

noncomputable section

open Set Filter Topology Manifold
open scoped Manifold ContDiff

namespace Cartan.BoundarylessNeighborhoodInverse

theorem map_nhds_of_full_rank
    {model target : Type*} [NormedAddCommGroup model] [NormedSpace ℝ model] [FiniteDimensional ℝ model]
    [NormedAddCommGroup target] [NormedSpace ℝ target] [FiniteDimensional ℝ target]
    {sourceChart targetChart source dest : Type*} [TopologicalSpace sourceChart] [TopologicalSpace targetChart]
    [TopologicalSpace source] [ChartedSpace sourceChart source] [TopologicalSpace dest] [ChartedSpace targetChart dest]
    {src : ModelWithCorners ℝ model sourceChart} {dst : ModelWithCorners ℝ target targetChart}
    [src.Boundaryless] [dst.Boundaryless] {mapping : source → dest} {point : source}
    (smooth : ContMDiffAt src dst 1 mapping point)
    (rank : Function.Injective (mfderiv src dst mapping point))
    (dimensions : Module.finrank ℝ model = Module.finrank ℝ target) :
    map mapping (𝓝 point) = 𝓝 (mapping point) := by
  let fromChart := extChartAt src point
  let toChart := extChartAt dst (mapping point)
  let written := toChart ∘ mapping ∘ fromChart.symm
  let derivative : model →L[ℝ] target := mfderiv src dst mapping point
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimensions
    (f := derivative.toLinearMap)).mp rank
  let equiv := (LinearEquiv.ofBijective derivative.toLinearMap ⟨rank, onto⟩).toContinuousLinearEquiv
  have regular : ContDiffAt ℝ 1 written (fromChart point) := by
    simpa only [src.range_eq_univ, contDiffWithinAt_univ] using (contMDiffAt_iff.mp smooth).2
  have deriv : HasFDerivAt written (equiv : model →L[ℝ] target) (fromChart point) := by
    have within := (smooth.mdifferentiableAt (by decide)).hasMFDerivAt.2
    exact within.hasFDerivAt (by rw [src.range_eq_univ]; exact univ_mem)
  let : CompleteSpace model := FiniteDimensional.complete ℝ model
  have localMap := (regular.hasStrictFDerivAt' deriv (by decide)).map_nhds_eq_of_equiv
  have inverseSource : map fromChart.symm (𝓝 (fromChart point)) = 𝓝 point := by
    simpa only [src.range_eq_univ, nhdsWithin_univ] using map_extChartAt_symm_nhdsWithin_range (I := src) point
  have inverseTarget : map toChart.symm (𝓝 (toChart (mapping point))) = 𝓝 (mapping point) := by
    simpa only [dst.range_eq_univ, nhdsWithin_univ] using map_extChartAt_symm_nhdsWithin_range (I := dst) (mapping point)
  have center : fromChart.symm (fromChart point) = point := fromChart.left_inv (mem_extChartAt_source point)
  have forward : map toChart (map mapping (𝓝 point)) = 𝓝 (toChart (mapping point)) := by
    simpa only [written, ← map_map, Function.comp_apply, inverseSource, center] using localMap
  calc
    _ = map (toChart.symm ∘ toChart ∘ mapping) (𝓝 point) := by
      apply Filter.map_congr
      filter_upwards [smooth.continuousAt (extChartAt_source_mem_nhds (I := dst) (mapping point))] with arg member
      exact (toChart.left_inv member).symm
    _ = _ := by rw [← map_map, ← map_map, forward, inverseTarget]

end Cartan.BoundarylessNeighborhoodInverse

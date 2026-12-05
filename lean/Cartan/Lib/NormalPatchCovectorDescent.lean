import Cartan.Lib.NormalPatchSurfaceAnalysis
import Cartan.Lib.PatchCovectorMetricEnergy

noncomputable section

open Set Filter Topology Cartan.Round Cartan.NormalTube
open Cartan.NormalPatchSurfaceAnalysis Cartan.PatchCovectorMetricEnergy
open scoped ContDiff

namespace Cartan.NormalPatchCovectorDescent

variable {dim amb : ℕ} {surface : Set (Space (dim + 2))}
    {normal : Space (dim + 2) → Space (dim + 2)} {field : Space (dim + 2) → ℝ}
    {geometry : Space (dim + 2) → Space amb}

def intrinsicSquared (dim : ℕ) {source target : ℕ} (surface : Set (Space source))
    (geometry : Space source → Space target) (field : Space source → ℝ) (point : Space source) : ℝ :=
  let patch := Round.patchAt dim surface point
  squared (geometry ∘ patch.chart) (field ∘ patch.chart) patch.base

theorem chosen_patch_at {source : ℕ} {surface : Set (Space source)} {point : Space source}
    (regular : Regular dim surface) (member : point ∈ surface) : (Round.patchAt dim surface point).At surface point := by
  have witness := regular point member
  simpa only [Round.patchAt, dif_pos witness] using witness.choose_spec

theorem intrinsicSquared_in_chart {chart : Space dim → Space (dim + 2)} {domain : Set (Space dim)}
    {base : Space dim} (reference : IsNormalChart surface normal chart domain) (inside : base ∈ domain)
    (regular : Regular dim surface) (scalar : SmoothAlong dim surface field)
    (geometryDiff : DifferentiableAt ℝ geometry (chart base)) :
    intrinsicSquared dim surface geometry field (chart base) = squared (geometry ∘ chart) (field ∘ chart) base := by
  let patch := Round.patchAt dim surface (chart base)
  obtain ⟨pointEq, otherDomain, otherInside, otherParam⟩ := chosen_patch_at regular (reference.mem inside)
  change patch.chart patch.base = chart base at pointEq
  change patch.base ∈ otherDomain at otherInside
  change ParametrizesOn surface patch.chart otherDomain at otherParam
  obtain ⟨coord, coordSmooth, coordEq, inverse⟩ := smooth_surface_coordinates reference inside
  let transition := coord ∘ patch.chart
  have center : transition patch.base = base := (congrArg coord pointEq).trans coordEq
  have otherSmooth := otherParam.2.1.contDiffAt (otherParam.1.mem_nhds otherInside)
  have coordDiff : DifferentiableAt ℝ transition patch.base :=
    ((pointEq.symm ▸ coordSmooth).comp patch.base otherSmooth).differentiableAt (by decide)
  have tends : Tendsto patch.chart (𝓝 patch.base) (𝓝[surface] (chart base)) :=
    le_of_eq ((map_chart_nhds otherParam otherInside).trans (congrArg (fun pt => 𝓝[surface] pt) pointEq))
  have relation : chart ∘ transition =ᶠ[𝓝 patch.base] patch.chart := inverse.comp_tendsto tends
  have chartDiff : DifferentiableAt ℝ chart (transition patch.base) := center ▸ reference.diffX inside
  have derivative := relation.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp patch.base chartDiff coordDiff] at derivative
  have injective : Function.Injective (fderiv ℝ transition patch.base) := by
    intro left right equal
    apply otherParam.2.2.1 _ otherInside
    rw [← derivative]
    exact congrArg (fderiv ℝ chart (transition patch.base)) equal
  have ambientDiff : DifferentiableAt ℝ (geometry ∘ chart) (transition patch.base) :=
    center ▸ geometryDiff.comp base (reference.diffX inside)
  have fieldDiff : DifferentiableAt ℝ (field ∘ chart) (transition patch.base) :=
    center ▸ (reference.contDiffAt_comp scalar inside).differentiableAt (by decide)
  change squared (geometry ∘ patch.chart) (field ∘ patch.chart) patch.base = _
  calc
    _ = squared ((geometry ∘ chart) ∘ transition) ((field ∘ chart) ∘ transition) patch.base :=
      squared_congr (relation.symm.fun_comp geometry) (relation.symm.fun_comp field)
    _ = _ := (squared_comp ambientDiff fieldDiff coordDiff injective).trans (congrArg _ center)

theorem field_and_squared_zero_off_support {source target : ℕ} {surface : Set (Space source)}
    {field : Space source → ℝ} (geometry : Space source → Space target) (regular : Regular dim surface)
    {point : Space source} (member : point ∈ surface) (outside : point ∉ closure (Function.support field ∩ surface)) :
    field point = 0 ∧ intrinsicSquared dim surface geometry field point = 0 := by
  have vanishes : field =ᶠ[𝓝[surface] point] 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds outside)] with site onSurface off
    change field site = 0
    by_contra h
    exact off (subset_closure ⟨h, onSurface⟩)
  refine ⟨vanishes.self_of_nhdsWithin member, ?_⟩
  let patch := Round.patchAt dim surface point
  obtain ⟨pointEq, domain, inside, param⟩ := chosen_patch_at regular member
  have tends : Tendsto patch.chart (𝓝 patch.base) (𝓝[surface] point) :=
    le_of_eq ((map_chart_nhds param inside).trans (congrArg (fun pt => 𝓝[surface] pt) pointEq))
  have zeroField : field ∘ patch.chart =ᶠ[𝓝 patch.base] (fun _ => (0 : ℝ)) := vanishes.comp_tendsto tends
  change squared (geometry ∘ patch.chart) (field ∘ patch.chart) patch.base = 0
  simp [squared, first, zeroField.fderiv_eq]

end Cartan.NormalPatchCovectorDescent

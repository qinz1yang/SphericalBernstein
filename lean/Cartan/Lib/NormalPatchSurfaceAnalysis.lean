import Cartan.Lib.NormalTubeGlobal

noncomputable section

open Set Filter Topology MeasureTheory Cartan.Round Cartan.NormalTube
open scoped ContDiff

namespace Cartan.NormalPatchSurfaceAnalysis

variable {dim amb : ℕ}

theorem map_chart_nhds {surface : Set (Space amb)} {chart : Space dim → Space amb}
    {domain : Set (Space dim)} {base : Space dim} (param : ParametrizesOn surface chart domain)
    (member : base ∈ domain) : map chart (𝓝 base) = 𝓝[surface] (chart base) := by
  obtain ⟨opened, _, _, embedding, region, regionOpen, image⟩ := param
  have rangeEq : range (fun coord : domain => chart coord) = chart '' domain := by
    ext point
    simp
  have source := (Topology.IsEmbedding.subtypeVal (p := fun coord => coord ∈ domain)).map_nhds_eq
    (⟨base, member⟩ : domain)
  rw [Subtype.range_coe, opened.nhdsWithin_eq member] at source
  rw [← source, map_map]
  change map (fun coord : domain => chart coord) _ = _
  rw [embedding.map_nhds_eq, rangeEq, image]
  exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (regionOpen.mem_nhds
    (image ▸ mem_image_of_mem chart member : chart base ∈ surface ∩ region).2))

theorem smooth_surface_coordinates {surface : Set (Space (dim + 2))}
    {normal : Space (dim + 2) → Space (dim + 2)} {chart : Space dim → Space (dim + 2)}
    {domain : Set (Space dim)} {base : Space dim} (regular : IsNormalChart surface normal chart domain)
    (member : base ∈ domain) : ∃ coord : Space (dim + 2) → Space dim,
      ContDiffAt ℝ ∞ coord (chart base) ∧ coord (chart base) = base ∧
      (chart ∘ coord) =ᶠ[𝓝[surface] (chart base)] id := by
  obtain ⟨radius, pos, _, _, inverse, _, openImage, leftInv, smooth⟩ := regular.local_tube member
  let box := chartBox base radius
  have boxOpen : IsOpen box := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have left (point) (near : point ∈ Metric.ball base radius) : inverse (chart point) = (point, 0, 1) := by
    simpa [tubeMap, normalPoint] using leftInv (point, 0, 1) ⟨near, by simp [pos]⟩
  have middle := Metric.mem_ball_self pos (x := base)
  have inImage : chart base ∈ tubeMap normal chart '' box :=
    ⟨(base, 0, 1), ⟨middle, by simp [pos]⟩, by simp [tubeMap, normalPoint]⟩
  refine ⟨fun point => (inverse point).1,
    (smooth.contDiffAt ((openImage box Subset.rfl boxOpen).mem_nhds inImage)).fst,
    congrArg Prod.fst (left base middle), ?_⟩
  rw [← map_chart_nhds regular.param member]
  apply Filter.eventually_map.mpr
  filter_upwards [show ∀ᶠ point in 𝓝 base, point ∈ Metric.ball base radius from Metric.ball_mem_nhds _ pos] with point near
  simp [Function.comp_apply, left point near]

theorem compact_surface_area_lt_top {surface : Set (Cartan.Sphere (dim + 1))}
    (compact : IsCompact surface) (regular : Regular dim (inSpace surface)) :
    (μH[(dim : ℝ)] : Measure (Cartan.Sphere (dim + 1))) surface < ⊤ := by
  rw [← (isometry_subtype_coe : Isometry (Subtype.val : Cartan.Sphere (dim + 1) → Space (dim + 2))).hausdorffMeasure_image
    (Or.inl (Nat.cast_nonneg dim))]
  change (μH[(dim : ℝ)] : Measure (Space (dim + 2))) (inSpace surface) < ⊤
  apply (compact.image continuous_subtype_val).measure_lt_top_of_nhdsWithin
  intro point member
  obtain ⟨⟨chart, base⟩, rfl, domain, inside, param⟩ := regular point member
  have smooth := param.2.1.contDiffAt (param.1.mem_nhds inside)
  obtain ⟨bound, region, near, lip⟩ := (smooth.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).exists_lipschitzOnWith
  obtain ⟨radius, pos, subset⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨chart '' Metric.ball base radius, ?_, ?_⟩
  · change chart '' Metric.ball base radius ∈ 𝓝[inSpace surface] (chart base)
    rw [← map_chart_nhds param inside]
    exact image_mem_map (Metric.ball_mem_nhds _ pos)
  · apply lt_of_le_of_lt ((lip.mono subset).hausdorffMeasure_image_le (Nat.cast_nonneg dim))
    rw [ENNReal.rpow_natCast]
    apply ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    have finite : (μH[(Module.finrank ℝ (Space dim) : ℝ)] : Measure (Space dim))
        (Metric.ball base radius) < ⊤ := measure_ball_lt_top
    simpa using finite

end Cartan.NormalPatchSurfaceAnalysis

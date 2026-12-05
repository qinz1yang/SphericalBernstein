import Cartan.Defs

noncomputable section

open Set Filter Manifold Topology Metric
open scoped Manifold ContDiff

namespace Cartan.StereoGraphAreaPieces

structure Piece (dim : ℕ) where
  chart : Vec dim → Sphere dim
  regular : ContMDiff 𝓘(ℝ, Vec dim) (𝓡 dim) 2 chart
  injective : Function.Injective chart
  rank : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Vec dim) (𝓡 dim) chart x)
  domain : Set (Vec dim)
  measurable : MeasurableSet domain
  region : Set (Vec dim)
  compact : IsCompact region
  subset : domain ⊆ region

theorem pieceFor {dim : ℕ} (center : Sphere dim) {part hull : Set (Sphere dim)} (hm : MeasurableSet part)
    (hk : IsCompact hull) (sub : part ⊆ hull) (avoid : -center ∉ hull) :
    ∃ patch : Piece dim, patch.chart '' patch.domain = part := by
  let chart := chartAt (Vec dim) center
  let model := 𝓡 dim
  letI : Fact (Module.finrank ℝ (Vec (dim+1)) = dim + 1) := ⟨finrank_euclideanSpace_fin⟩
  have tgt : chart.target = univ := stereographic'_target _
  have src : chart.source = {-center}ᶜ := stereographic'_source _
  have covered : hull ⊆ chart.source := fun point inside => by
    rw [src]; exact fun eq => avoid ((show point = -center from eq) ▸ inside)
  have sm : ContMDiff 𝓘(ℝ, Vec dim) model 2 chart.symm := by
    have reg := contMDiffOn_chart_symm (I := model) (n := 2) (x := center)
    exact contMDiffOn_univ.mp (tgt ▸ reg)
  have allMem (x : Vec dim) : x ∈ chart.target := tgt ▸ mem_univ _
  have inj : Function.Injective chart.symm := fun a b eq =>
    (chart.right_inv (allMem a)).symm.trans ((congrArg chart eq).trans (chart.right_inv (allMem b)))
  have rank (x : Vec dim) : Function.Injective (mfderiv 𝓘(ℝ, Vec dim) model chart.symm x) := by
    have inv : (fun y => chart (chart.symm y)) = id := funext fun y => chart.right_inv (allMem y)
    have chain := mfderiv_comp (I := 𝓘(ℝ, Vec dim)) (I' := model) (I'' := 𝓘(ℝ, Vec dim)) x
      ((contMDiffOn_chart (I := model) (n := 1) (x := center)).mdifferentiableOn (by decide) _
        (chart.map_target (allMem x)) |>.mdifferentiableAt (chart.open_source.mem_nhds (chart.map_target (allMem x))))
      (sm.mdifferentiableAt (by decide))
    rw [show (⇑chart ∘ ⇑chart.symm) = id from inv, mfderiv_id] at chain
    intro a b eq
    exact congrArg (fun op : Vec dim →L[ℝ] Vec dim => op a) chain |>.trans
      ((congrArg (mfderiv model 𝓘(ℝ, Vec dim) chart (chart.symm x)) eq).trans
        (congrArg (fun op : Vec dim →L[ℝ] Vec dim => op b) chain.symm))
  let region := chart '' hull
  let domain := chart.symm ⁻¹' part
  have subregion : domain ⊆ region := fun x hx => ⟨chart.symm x, sub hx, chart.right_inv (allMem x)⟩
  refine ⟨⟨chart.symm, sm, inj, rank, domain, hm.preimage sm.continuous.measurable, region,
    hk.image_of_continuousOn (chart.continuousOn.mono covered), subregion⟩, ?_⟩
  exact Subset.antisymm (image_preimage_subset _ _) (fun x hx =>
    ⟨chart x, show chart.symm (chart x) ∈ part by rwa [chart.left_inv (covered (sub hx))],
      chart.left_inv (covered (sub hx))⟩)

theorem exists_pieces (dim : ℕ) : ∃ first second : Piece dim,
    Disjoint (first.chart '' first.domain) (second.chart '' second.domain) ∧
    first.chart '' first.domain ∪ second.chart '' second.domain = univ := by
  let pole : Sphere dim := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let first := {x : Sphere dim | dist x pole ≤ dist x (-pole)}
  let second := {x : Sphere dim | dist x (-pole) ≤ dist x pole}
  have cf : IsClosed first := isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have cs : IsClosed second := isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have ne := ne_neg_of_mem_unit_sphere ℝ pole
  have hf : -pole ∉ first := by simpa [first] using ne.symm
  have hs : -(-pole) ∉ second := by simpa [second] using ne
  have sub : firstᶜ ⊆ second := fun x hx => le_of_not_ge (show ¬dist x pole ≤ dist x (-pole) from hx)
  obtain ⟨left, hleft⟩ := pieceFor pole cf.measurableSet cf.isCompact Subset.rfl hf
  obtain ⟨right, hright⟩ := pieceFor (-pole) cf.measurableSet.compl cs.isCompact sub hs
  exact ⟨left, right, by rw [hleft, hright]; exact disjoint_compl_right,
    by rw [hleft, hright, union_compl_self]⟩

end Cartan.StereoGraphAreaPieces

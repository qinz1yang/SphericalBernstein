import Cartan.Lib.PhysicalSlopeCharts

noncomputable section

open Set Metric Manifold Topology Function
open scoped Manifold ContDiff

namespace Cartan.EmbeddedSlopeBallCoordinates

private theorem centered_change {dim : ℕ} {domain : Set (Vec dim)} {origin : Vec dim}
    (opened : IsOpen domain) (inside : origin ∈ domain) :
    ∃ change : Diffeomorph (𝓡 dim) (𝓡 dim) (Vec dim) (Vec dim) 4,
      change 0 = origin ∧ MapsTo change (ball 0 4) domain := by
  obtain ⟨radius, positive, contained⟩ := Metric.mem_nhds_iff.mp (opened.mem_nhds inside)
  let factor := radius / 4
  have factor_pos : 0 < factor := by dsimp [factor]; positivity
  let change : Diffeomorph (𝓡 dim) (𝓡 dim) (Vec dim) (Vec dim) 4 := {
    toFun := fun site => factor • site + origin
    invFun := fun site => factor⁻¹ • (site - origin)
    left_inv := fun site => by simp [smul_smul, factor_pos.ne']
    right_inv := fun site => by simp [smul_smul, factor_pos.ne']
    contMDiff_toFun := ((contDiff_id.const_smul factor).add contDiff_const).contMDiff
    contMDiff_invFun := ((contDiff_id.sub contDiff_const).const_smul factor⁻¹).contMDiff }
  refine ⟨change, by change factor • (0 : Vec dim) + origin = origin; simp, ?_⟩
  intro site member
  apply contained
  rw [Metric.mem_ball, dist_eq_norm] at member ⊢
  change ‖factor • site + origin - origin‖ < radius
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos factor_pos]
  rw [sub_zero] at member
  calc
    factor * ‖site‖ < factor * 4 := mul_lt_mul_of_pos_left member factor_pos
    _ = radius := by dsimp [factor]; ring

theorem exists_chart {dim amb : ℕ} {Source : Type*} [TopologicalSpace Source]
    [ChartedSpace (Vec dim) Source] [IsManifold (𝓡 dim) 4 Source]
    {position : Source → Vec amb} (smooth : ContMDiff (𝓡 dim) (𝓡 amb) 4 position)
    (embedding : IsEmbedding position) (foot : Source)
    (imm : IsImmersionAt (𝓡 dim) (𝓡 amb) 4 position foot) :
    ∃ decode : PartialDiffeomorph (𝓡 dim) (𝓡 dim) (Vec dim) Source 4,
      ball (0 : Vec dim) 4 ⊆ decode.source ∧ decode 0 = foot ∧
      ∃ chart : PhysicalSlopeCharts.BallChart dim amb (range position),
        chart.param = position ∘ decode := by
  let sourceChart : PartialDiffeomorph (𝓡 dim) (𝓡 dim) Source (Vec dim) 4 := {
    toPartialEquiv := imm.domChart.toPartialEquiv
    open_source := imm.domChart.open_source
    open_target := imm.domChart.open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas imm.domChart_mem_maximalAtlas
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas imm.domChart_mem_maximalAtlas }
  obtain ⟨change, centered, fits⟩ := centered_change imm.domChart.open_target
    (imm.domChart.map_source imm.mem_domChart_source)
  let decode := change.toPartialDiffeomorph.trans sourceChart.symm
  have domain : ball (0 : Vec dim) 4 ⊆ decode.source := fun site member =>
    ⟨mem_univ site, fits member⟩
  have origin : decode 0 = foot := by
    change imm.domChart.symm (change 0) = foot
    rw [centered, imm.domChart.left_inv imm.mem_domChart_source]
  have opened := decode.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball domain
  obtain ⟨hood, hood_open, image⟩ := embedding.isInducing.image_eq_isOpen_inter_range opened
  let param := position ∘ decode
  have patch_image : param '' ball 0 4 = hood ∩ range position := by
    rw [← image]; exact Set.image_comp position decode _
  have maps : MapsTo param (ball 0 4) imm.codChart.source := fun site member =>
    imm.source_subset_preimage_source (imm.domChart.map_target (fits member))
  let region := hood ∩ imm.codChart.source
  have region_image : param '' ball 0 4 = range position ∩ region := by
    ext value
    constructor
    · intro member
      have in_hood := patch_image ▸ member
      exact ⟨in_hood.2, in_hood.1, maps.image_subset member⟩
    · intro member
      exact patch_image.symm ▸ ⟨member.2.1, member.1⟩
  let project : Vec amb → Vec dim := fun value => change.symm (imm.equiv.symm value).1
  have project_smooth : ContDiff ℝ 4 project :=
    change.symm.contDiff.comp (contDiff_fst.comp imm.equiv.symm.contDiff)
  have ambient_smooth : ContDiffOn ℝ 4 imm.codChart imm.codChart.source :=
    (contMDiffOn_of_mem_maximalAtlas imm.codChart_mem_maximalAtlas).contDiffOn
  refine ⟨decode, domain, origin, ⟨param, project ∘ imm.codChart, region,
    hood_open.inter imm.codChart.open_source,
    (smooth.comp_contMDiffOn (decode.contMDiffOn.mono domain)).contDiffOn,
    ((project_smooth.comp_contDiffOn ambient_smooth).mono inter_subset_right).of_le (by decide),
    region_image, ?_⟩, rfl⟩
  intro site member
  have written : imm.codChart (position (imm.domChart.symm (change site))) =
      imm.equiv (change site, 0) := imm.writtenInCharts (by simpa using fits member)
  change change.symm (imm.equiv.symm (imm.codChart (position (imm.domChart.symm (change site))))).1 = site
  rw [written, imm.equiv.symm_apply_apply, change.symm_apply_apply]

end Cartan.EmbeddedSlopeBallCoordinates

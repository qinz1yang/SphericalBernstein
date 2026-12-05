import Cartan.Lib.SheetWindowInverseEstimates
import Cartan.Lib.SheetWindowSphereTransport

noncomputable section

open Set Filter Metric Topology Function
open scoped ContDiff

namespace Cartan.SheetWindowProjectedCover

open FoldedGateImages FoldedGateSheetLimits SheetWindowRetraction SheetWindowSphereTransport
open SheetWindowInverseEstimates

private theorem fiber_confinement {dim : ℕ} {surfaces : ℕ → Surface dim} {limit : Surface dim}
    (convergence : Tendsto surfaces atTop (𝓝 limit)) {retract : Vec (dim + 6) → Vec (dim + 6)}
    (continuous : Continuous retract) (fixed : EqOn retract id (carrier limit))
    {point : Vec (dim + 6)} {region : Set (Vec (dim + 6))} (opened : IsOpen region) (inside : point ∈ region) :
    ∃ radius > 0, ∀ᶠ index in atTop, ∀ arg ∈ carrier (surfaces index),
      retract arg ∈ ball point radius → arg ∈ region := by
  obtain ⟨radius, positive, fits⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds inside)
  have contains : carrier limit ⊆ region ∪ retract ⁻¹' (closedBall point radius)ᶜ := by
    intro arg member
    by_cases near : arg ∈ closedBall point radius
    · exact Or.inl (fits near)
    · exact Or.inr (by simpa only [mem_preimage, fixed member, id_eq, mem_compl_iff] using near)
  refine ⟨radius, positive, ?_⟩
  filter_upwards [eventually_subset convergence (opened.union (isClosed_closedBall.isOpen_compl.preimage continuous)) contains]
    with index captured
  intro arg onSheet near
  exact (captured onSheet).resolve_right (fun outside => outside (ball_subset_closedBall near))

private theorem local_lifts {dim : ℕ} {surfaces : ℕ → Surface dim} {limit : Surface dim}
    (sheets : SmoothSheetLimit surfaces limit) {retract : Vec (dim + 6) → Vec (dim + 6)}
    (regular : ContDiff ℝ ∞ retract) (fixed : EqOn retract id (carrier limit))
    (lands : ∀ᶠ index in atTop, MapsTo retract (carrier (surfaces index)) (carrier limit))
    (point : Vec (dim + 6)) (member : point ∈ carrier limit) :
    ∃ region : Set (Vec (dim + 6)), IsOpen region ∧ point ∈ region ∧
      ∀ᶠ index in atTop, ∀ arg ∈ region, arg ∈ carrier limit →
        LiftAt retract (carrier (surfaces index)) arg := by
  obtain ⟨site, siteMem, rfl⟩ := member
  have member : site.val ∈ carrier limit := ⟨site, siteMem, rfl⟩
  obtain ⟨window, charts, chart, inside, present, presentations, uniformly⟩ := sheets.2 site siteMem
  let base := window.coordinate site.val
  let project := window.coordinate ∘ retract
  let projected := fun index => project ∘ charts index
  have projectReg : ContDiff ℝ ∞ project := window.coordinate_smooth.comp regular
  obtain ⟨baseBound, chartBase⟩ := chart_read present member inside
  change chart base = site.val at chartBase
  have inner : base ∈ ball 0 (3 / 2 : ℝ) := closedBall_subset_ball (by norm_num : (1 : ℝ) < 3/2) baseBound
  have outer : base ∈ ball 0 (2 : ℝ) := ball_subset_ball (by norm_num : (3/2 : ℝ) ≤ 2) inner
  have nearOuter := isOpen_ball.mem_nhds outer
  have chartReg := (present.1 base outer).contDiffAt nearOuter
  obtain ⟨valueLimit, derivLimit⟩ := joint_jets uniformly (mem_of_superset (isOpen_ball.mem_nhds inner) ball_subset_closedBall) chartReg
  have read : project ∘ chart =ᶠ[𝓝 base] id := by
    filter_upwards [nearOuter] with arg ha
    obtain ⟨onSheet, equal⟩ := present.2.1 arg ha
    simpa only [project, comp_apply, fixed onSheet, id_eq] using equal
  have late : ∀ᶠ arg : ℕ × Vec (dim + 4) in atTop ×ˢ 𝓝 base, ContDiffAt ℝ ∞ (charts arg.1) arg.2 := by
    filter_upwards [tendsto_fst.eventually presentations, tendsto_snd.eventually nearOuter] with arg hi ha
    exact (hi.1 _ ha).contDiffAt (isOpen_ball.mem_nhds ha)
  have derivative := projected_derivative projectReg chartReg valueLimit derivLimit late read
  have values : Tendsto (fun index => projected index base) atTop (𝓝 base) := by
    have atBase := valueLimit.comp (tendsto_id.prodMk (tendsto_const_nhds (x := base)))
    have result : Tendsto (fun index => projected index base) atTop (𝓝 (project (chart base))) :=
      (projectReg.continuous.tendsto _).comp atBase
    have centerEq : project (chart base) = base := by
      simp only [project, comp_apply, chartBase, fixed member, id_eq, base]
    rwa [centerEq] at result
  let condition := fun index arg => arg ∈ ball (0 : Vec (dim + 4)) 2 ∧ retract (charts index arg) ∈ window.region
  have inRegion := (regular.continuous.tendsto (chart base)).comp valueLimit
  rw [chartBase, fixed member, id_eq] at inRegion
  have conditions : ∀ᶠ arg : ℕ × Vec (dim + 4) in atTop ×ˢ 𝓝 base,
      ContDiffAt ℝ ∞ (projected arg.1) arg.2 ∧ condition arg.1 arg.2 := by
    filter_upwards [late, tendsto_snd.eventually nearOuter, inRegion.eventually (window.region_open.mem_nhds inside)] with arg hs hb hw
    exact ⟨projectReg.contDiffAt.comp _ hs, hb, hw⟩
  obtain ⟨radius, positive, small, smallPos, inverses⟩ := local_inverses values derivative conditions
  let sourceRegion := window.region ∩ window.coordinate ⁻¹' ball base radius
  have sourceOpen : IsOpen sourceRegion := window.region_open.inter (isOpen_ball.preimage window.coordinate_smooth.continuous)
  have sourceMem : site.val ∈ sourceRegion := ⟨inside, mem_ball_self positive⟩
  obtain ⟨delta, deltaPos, confined⟩ := fiber_confinement sheets.1 regular.continuous fixed sourceOpen sourceMem
  let region := ball site.val delta ∩ (window.region ∩ window.coordinate ⁻¹' ball base small)
  have opened : IsOpen region := isOpen_ball.inter (window.region_open.inter (isOpen_ball.preimage window.coordinate_smooth.continuous))
  refine ⟨region, opened, ⟨mem_ball_self deltaPos, inside, mem_ball_self smallPos⟩, ?_⟩
  filter_upwards [inverses, presentations, lands, confined] with index inv indexed maps capture
  obtain ⟨equiv, formula, sourceEq, covers, inverseReg, sourceInfo⟩ := inv
  intro arg harg onLimit
  have target := covers harg.2.2
  have pre := equiv.map_target target
  have data := sourceInfo _ pre
  let lift := charts index ∘ equiv.symm ∘ window.coordinate
  have onSheet : lift arg ∈ carrier (surfaces index) := (indexed.2.1 _ data.1).1
  refine ⟨lift, ?_, onSheet, ?_, ?_⟩
  · apply ((indexed.1 _ data.1).contDiffAt (isOpen_ball.mem_nhds data.1)).comp arg
    exact ((inverseReg _ target).contDiffAt (equiv.open_target.mem_nhds target)).comp arg window.coordinate_smooth.contDiffAt
  · have labelEq : window.coordinate (retract (lift arg)) = window.coordinate arg := by
      have equal := equiv.right_inv target
      rwa [show equiv (equiv.symm (window.coordinate arg)) = projected index (equiv.symm (window.coordinate arg))
        from congrFun formula _] at equal
    exact (chart_read present (maps onSheet) data.2).2.symm.trans
      ((congrArg chart labelEq).trans (chart_read present onLimit harg.2.1).2)
  · filter_upwards [opened.mem_nhds harg] with other ho
    intro preimage onIndexed same
    have inSource := capture preimage onIndexed (same ▸ ho.1)
    have inChart : window.coordinate preimage ∈ equiv.source := sourceEq ▸ inSource.2
    have readPre := (chart_read indexed onIndexed inSource.1).2
    have labelEq : equiv (window.coordinate preimage) = window.coordinate other := by
      rw [congrFun formula]
      change window.coordinate (retract (charts index (window.coordinate preimage))) = _
      rw [readPre, same]
    change charts index (equiv.symm (window.coordinate other)) = preimage
    rw [← labelEq, equiv.left_inv inChart, readPre]

theorem eventually_lifts {dim : ℕ} {surfaces : ℕ → Surface dim} {limit : Surface dim}
    (sheets : SmoothSheetLimit surfaces limit) {retract : Vec (dim + 6) → Vec (dim + 6)}
    (regular : ContDiff ℝ ∞ retract) (fixed : EqOn retract id (carrier limit))
    (lands : ∀ᶠ index in atTop, MapsTo retract (carrier (surfaces index)) (carrier limit)) :
    ∀ᶠ index in atTop, ∀ point ∈ carrier limit, LiftAt retract (carrier (surfaces index)) point := by
  let good : Set (ℕ × Vec (dim + 6)) := {arg | arg.2 ∈ carrier limit → LiftAt retract (carrier (surfaces arg.1)) arg.2}
  have near : good ∈ atTop ×ˢ 𝓝ˢ (carrier limit) := by
    apply (compact_carrier limit).mem_prod_nhdsSet_of_forall
    intro point member
    obtain ⟨region, opened, inside, tail⟩ := local_lifts sheets regular fixed lands point member
    filter_upwards [tendsto_fst.eventually tail, tendsto_snd.eventually (opened.mem_nhds inside)] with arg hi ha
    exact hi _ ha
  obtain ⟨indices, tail, region, contains, fits⟩ := Filter.mem_prod_iff.mp near
  filter_upwards [tail] with index hi
  intro point hp
  exact fits (show (index, point) ∈ indices ×ˢ region from ⟨hi, subset_of_mem_nhdsSet contains hp⟩) hp

end Cartan.SheetWindowProjectedCover

import Cartan.Lib.FoldedEndpointRadialChartRank
import Cartan.Lib.FoldedEndpointOrbits

noncomputable section

open Function Set Filter Topology
open scoped ContDiff

set_option maxHeartbeats 900000

namespace Cartan.FoldedEndpointPrincipalMeridian

open Folded FoldedCenterPreparation FoldedEndpointRadialWeights FoldedEndpointMeridianRank
open FoldedEndpointGraphChart FoldedEndpointAngularFrame FoldedEndpointRadialChartRank

private theorem graph_at (sectionMap : Field (Vec 4)) (height : Field ℝ) {param : ℝ} (hp : 0 < param)
    (site : ℝ × ℝ) (unit : ‖uncurry sectionMap site‖ = 1) (inside : entry sectionMap site ∈ Ioo (0 : ℝ) 1) :
    uncurry (physicalAngularGraph param sectionMap height) site =
      (graph param (sectionSlice sectionMap) height ∘ (fun arg : ℝ × ℝ => (entry sectionMap arg,arg.2))) site :=
  graph_sample sectionMap height site hp unit inside

private theorem graph_germ {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    (height : Field ℝ) {site : ℝ × ℝ} (inside : interior site.1 site.2) :
    let sectionMap := roundSection data rows
    uncurry (physicalAngularGraph param sectionMap height) =ᶠ[𝓝 site]
      graph param (sectionSlice sectionMap) height ∘ (fun arg => (entry sectionMap arg,arg.2)) := by
  have near : Ioo (0 : ℝ) (Real.pi/2) ×ˢ Ioo (0 : ℝ) (Real.pi/6) ∈ 𝓝 site :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
  dsimp only
  filter_upwards [near] with arg valid
  have hl : arg.2 ∈ SharpContinuation.labels := ⟨by linarith [valid.2.1,Real.pi_pos],valid.2.2.le⟩
  obtain ⟨unit,bound,_⟩ := sample_data tube regular buffer arg valid.1 hl
  exact graph_at (roundSection data rows) height hp arg unit bound

theorem immersed_graph {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    {height : Field ℝ} (smoothHeight : SharpContinuation.ChamberSmooth height)
    (size : ∀ time label, label ∈ SharpContinuation.labels → |height time label| ≤ 1/2^18)
    {site : ℝ × ℝ} (inside : interior site.1 site.2) :
    let field := uncurry (physicalAngularGraph param (roundSection data rows) height)
    ContDiffAt ℝ ∞ field site ∧ Injective (fderiv ℝ field site) := by
  let sectionMap := roundSection data rows
  let key := fun arg : ℝ × ℝ => (entry sectionMap arg,arg.2)
  let value := entry sectionMap site
  let time := logRadius value
  let points := sectionSlice sectionMap
  have valid : site.2 ∈ SharpContinuation.labels := ⟨by linarith [inside.2.1,Real.pi_pos],inside.2.2.le⟩
  obtain ⟨_,entryRange,es⟩ := sample_data tube regular buffer site inside.1 valid
  have pos := Real.sin_pos_of_pos_of_lt_pi inside.1.1 (by linarith [inside.1.2,Real.pi_pos])
  have sectionSmooth := FoldedEndpointRegularSlice.round_smooth tube regular (site := site) (sq_pos_of_pos pos)
  have negative := Proof.buffered_meridian_signed_axial_slope sectionMap buffer.radial site
    ⟨⟨inside.1.1,inside.1.2.le⟩,valid⟩ (sectionSmooth.of_le (by simp))
  have keyRank : Injective (fderiv ℝ key site) :=
    radial_coordinates_rank (scalar := entry sectionMap) (es.differentiableAt (by simp)) negative
  have ks : ContDiffAt ℝ ∞ key site := es.prodMk contDiffAt_snd
  have domain : univ ×ˢ Ioo (0 : ℝ) (Real.pi/6) ∈ 𝓝 (time,site.2) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial,inside.2⟩
  have smooth : ContDiffAt ℝ ∞ (graph param points height) (key site) := graph_smooth (points := points)
    (value := value) hp entryRange (log_slice tube regular buffer time valid).1
    (log_normal tube regular buffer time valid).1 (smoothHeight.contDiffAt domain)
  have immersion := cylinder_angular_ne tube regular buffer (time := time) inside.2 smoothHeight (size time site.2 valid)
  have rank := graph_rank (param := param) (points := points) (height := height) (value := value) (label := site.2)
    hp entryRange (smooth.differentiableAt (by simp)) immersion
  have germ := graph_germ hp tube regular buffer height inside
  dsimp only at germ ⊢
  refine ⟨(smooth.comp site ks).congr_of_eventuallyEq germ, ?_⟩
  rw [germ.fderiv_eq, fderiv_comp site (smooth.differentiableAt (by simp)) (ks.differentiableAt (by simp))]
  exact rank.comp keyRank

private theorem independent_of_injective {field : Field (Vec 4)} {site : ℝ × ℝ}
    (diff : DifferentiableAt ℝ (uncurry field) site) (inj : Injective (fderiv ℝ (uncurry field) site)) :
    LinearIndependent ℝ (fun index : Fin 2 => derivAxis index field site.1 site.2) := by
  simp_rw [PhysicalChamberJets.axis_eq_fderiv diff]
  rw [linearIndependent_fin2]
  let linear := fderiv ℝ (uncurry field) site
  constructor
  · change linear (0,1) ≠ 0
    intro zero
    have bad : ((0,1) : ℝ × ℝ) = 0 := inj (zero.trans linear.map_zero.symm)
    exact one_ne_zero (congrArg Prod.snd bad : (1:ℝ) = 0)
  · intro scalar
    change scalar • linear (0,1) ≠ linear (1,0)
    rw [← map_smul]; intro bad
    have eqn := congrArg Prod.fst (inj bad)
    simp at eqn

private theorem physical_gaps (param value : ℝ) (point : Vec 3) (index : Fin 3) :
    gap (place param value point).ofLp index = radius param value * sliceGap point index := by
  fin_cases index <;> simp [gap,place,sliceGap] <;> ring

private theorem log_gap {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) (time label height : ℝ)
    (valid : label ∈ Ioo (0 : ℝ) (Real.pi/6)) (bound : |height| ≤ 1/2^18) (index : Fin 3) :
    0 < sliceGap (parallelSlice (sectionSlice sectionMap) time label height) index := by
  have hl : label ∈ SharpContinuation.labels := ⟨by linarith [valid.1,Real.pi_pos],valid.2.le⟩
  obtain ⟨lower,pos,stretch⟩ := buffer.stretches
  have mem := FoldedSlice.targetLevel_mem time
  have reference := FoldedOrbitGapForms.half_source_bounds valid
  have source : 0 < FoldedSquareTube.sourceGap label index := by
    fin_cases index
    · exact lt_of_lt_of_le (by norm_num) reference.1
    · exact lt_of_lt_of_le (by norm_num) reference.2.1
    · exact (sub_pos.mpr valid.2).trans_le reference.2.2
  have margin := (mul_pos pos source).trans_le ((stretch _ ⟨mem.1.le,mem.2⟩ label hl height bound).2 index)
  have same : sectionSlice sectionMap time = sliceAtSquare sectionMap (FoldedSlice.targetLevel time) := rfl
  simpa only [parallelSlice,sliceNormal,derivAxis,ite_eq_right (by decide : (1:Fin 2) ≠ 0),same] using margin

theorem regular {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regularRows : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    {height : Field ℝ} (smoothHeight : SharpContinuation.ChamberSmooth height)
    (size : ∀ time label, label ∈ SharpContinuation.labels → |height time label| ≤ 1/2^18) :
    FoldedEndpointOrbits.RegularMeridian (physicalAngularGraph param (roundSection data rows) height) := by
  intro beta label inside
  let sectionMap := roundSection data rows
  let value := entry sectionMap (beta,label)
  let time := logRadius value
  have valid : label ∈ SharpContinuation.labels := ⟨by linarith [inside.2.1,Real.pi_pos],inside.2.2.le⟩
  obtain ⟨smooth,rank⟩ := immersed_graph hp tube regularRows buffer smoothHeight size (site := (beta,label)) inside
  refine ⟨smooth.of_le (by simp),unit_sample hp tube regularRows buffer height inside.1 valid,
    independent_of_injective (site := (beta,label)) (smooth.differentiableAt (by simp)) rank, ?_, ?_⟩
  all_goals
    obtain ⟨unit,entryRange,_⟩ := sample_data tube regularRows buffer (beta,label) inside.1 valid
    have atSite := graph_sample sectionMap height (beta,label) hp unit entryRange
    dsimp only [Function.uncurry] at atSite
    rw [atSite]
  · exact (entries hp entryRange).2.2.1.1
  · intro index
    apply (physical_gaps param value _ index).symm ▸ mul_pos (entries hp entryRange).2.2.2 _
    exact log_gap buffer time label (height time label) inside.2 (size time label valid) index

end Cartan.FoldedEndpointPrincipalMeridian

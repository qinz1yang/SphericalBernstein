import Cartan.Lib.FoldedLogMeridianModel
import Cartan.Lib.MeridianAngularSampling
import Cartan.Lib.FoldedEndpointOrbitClosure
import Cartan.Lib.FoldedEndpointSignedGraph
import Cartan.Lib.FoldedReflectionBinding

noncomputable section

open Set Filter Function Topology MeasureTheory Real
open scoped ContDiff

set_option maxHeartbeats 1500000

namespace Cartan.FoldedLogOrbitPatches

open Folded SharpContinuation FoldedCenterPreparation FoldedLogMeridianWeights FoldedLogMeridianModel
open MeridianAngularSampling MeridianAngularFiber

abbrev signedStrip := (univ : Set ℝ) ×ˢ labels

def flip (site : ℝ × ℝ) := (site.1,-site.2)

def orbits (dim : ℕ) (field : Field (Vec 4)) (sites : Set (ℝ × ℝ)) : Set (Sphere (dim+5)) :=
  {point | ∃ site ∈ sites, point ∈ meridianOrbit dim (uncurry field site)}

theorem orbits_mono {dim : ℕ} {field : Field (Vec 4)} {first second : Set (ℝ × ℝ)} (sub : first ⊆ second) :
    orbits dim field first ⊆ orbits dim field second := fun _ ⟨site,hs,mem⟩ => ⟨site,sub hs,mem⟩

theorem orbits_congr {dim : ℕ} {first second : Field (Vec 4)} {sites : Set (ℝ × ℝ)}
    (agree : EqOn (uncurry first) (uncurry second) sites) : orbits dim first sites = orbits dim second sites := by
  ext point; constructor <;> rintro ⟨site,hs,mem⟩ <;> exact ⟨site,hs,by simpa only [agree hs] using mem⟩

theorem sweep_eq (dim : ℕ) (field : Field (Vec 4)) {sites : Set (ℝ × ℝ)} (unit : ∀ site ∈ sites, ‖uncurry field site‖ = 1) :
    sweep dim field '' (sites ×ˢ angles dim) = Subtype.val '' orbits dim field sites := by
  ext value; constructor
  · rintro ⟨⟨site,angle⟩,⟨hs,ha⟩,rfl⟩
    have mem : sample (uncurry field site) angle ∈ sample (uncurry field site) '' angles dim := ⟨angle,ha,rfl⟩
    rw [orbit_image (unit site hs)] at mem
    obtain ⟨point,inside,eqn⟩ := mem
    exact ⟨point,⟨site,hs,inside⟩,eqn⟩
  · rintro ⟨point,⟨site,hs,member⟩,rfl⟩
    have mem : point.val ∈ Subtype.val '' meridianOrbit dim (uncurry field site) := ⟨point,member,rfl⟩
    rw [← orbit_image (unit site hs)] at mem
    obtain ⟨angle,ha,eqn⟩ := mem
    exact ⟨(site,angle),⟨hs,ha⟩,eqn⟩

theorem compact_orbits (dim : ℕ) {field : Field (Vec 4)} {sites : Set (ℝ × ℝ)} (compact : IsCompact sites)
    (hc : ContinuousOn (uncurry field) sites) (unit : ∀ site ∈ sites, ‖uncurry field site‖ = 1) :
    IsCompact (orbits dim field sites) := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [← sweep_eq dim field unit]
  apply (compact.prod (angles_compact dim)).image_of_continuousOn
  change ContinuousOn (uncurry (sample (dim := dim)) ∘ fun pair : (ℝ × ℝ) × Vec (dim+5) => (uncurry field pair.1,pair.2)) _
  exact (sample_smooth dim).continuous.comp_continuousOn
    ((hc.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk continuous_snd.continuousOn)

variable {data : MovingData} {param : ℝ} {rows : BandRows}

theorem model_continuous (hp : 0 < param) (tube : BufferedTube data param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) {height : Field ℝ} (hc : ContinuousOn (uncurry height) signedStrip) :
    ContinuousOn (uncurry (model param (roundSection data rows) height)) signedStrip := by
  let points := sectionSlice (roundSection data rows)
  have ps : ContinuousOn (uncurry points) signedStrip := fun site h =>
    (FoldedEndpointAngularFrame.log_slice tube regular buffer site.1 h.2).1.continuousAt.continuousWithinAt
  have ns : ContinuousOn (uncurry (sliceNormal points)) signedStrip := fun site h =>
    (FoldedEndpointAngularFrame.log_normal tube regular buffer site.1 h.2).1.continuousAt.continuousWithinAt
  have rs : Continuous (radius param) := continuous_iff_continuousAt.mpr fun time => (radius_derivative hp time).continuousAt
  have axs : Continuous (axis param) := continuous_iff_continuousAt.mpr fun time => (axis_derivative hp time).continuousAt
  exact FoldedLogMeridianModel.insert.continuous.comp_continuousOn (((rs.comp continuous_fst).continuousOn.smul
    (((Real.continuous_cos.comp_continuousOn hc).smul ps).add ((Real.continuous_sin.comp_continuousOn hc).smul ns))).prodMk (axs.comp continuous_fst).continuousOn)

private theorem lift_unit (hp : 0 < param) (angular : Field (Vec 3)) (site : ℝ × ℝ) (unit : ‖uncurry angular site‖ = 1) :
    ‖uncurry (lift param angular) site‖ = 1 :=
  FoldedEndpointRadialWeights.weighted_unit (radius param site.1) (axis param site.1) (uncurry angular site) unit (unit_weights hp site.1)

theorem model_unit (hp : 0 < param) (tube : BufferedTube data param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) (height : Field ℝ) (site : ℝ × ℝ) (member : site ∈ signedStrip) :
    ‖uncurry (model param (roundSection data rows) height) site‖ = 1 := by
  have unit := FoldedEndpointAngularFrame.parallel_unit tube regular buffer site.1 member.2 (uncurry height site)
  exact lift_unit hp (ray (sectionSlice (roundSection data rows)) height) site unit

private theorem closure_reparam (dim : ℕ) {physical cylindrical : Field (Vec 4)}
    (forward : ∀ beta ∈ Ioo (0 : ℝ) (π/2), ∀ label ∈ labels, ∃ time, physical beta label = cylindrical time label)
    (backward : ∀ time, ∀ label ∈ labels, ∃ beta ∈ Ioo (0 : ℝ) (π/2), cylindrical time label = physical beta label) :
    closure (FoldedEndpointOrbitClosure.samples dim physical) = closure (orbits dim cylindrical signedStrip) := by
  apply congrArg closure
  ext point; constructor
  · rintro ⟨beta,hb,label,hl,mem⟩
    obtain ⟨time,eqn⟩ := forward beta hb label hl
    exact ⟨(time,label),⟨trivial,hl⟩,by simpa only [uncurry,← eqn] using mem⟩
  · rintro ⟨⟨time,label⟩,member,mem⟩
    obtain ⟨beta,hb,eqn⟩ := backward time label member.2
    exact ⟨beta,hb,label,member.2,by simpa only [uncurry,eqn] using mem⟩

theorem graph_closure {dim : ℕ} (hp : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (buffer : SectionBuffer (roundSection data rows)) (height : Field ℝ) :
    graphRange dim (roundSection data rows) height = closure (orbits dim (model (parameter dim) (roundSection data rows) height) signedStrip) := by
  apply closure_reparam dim (physical := physicalAngularGraph _ _ height) (cylindrical := model _ _ height)
  · intro beta hb label hl; exact ⟨_,sample_eq hp tube buffer height hb hl⟩
  · intro time label hl; obtain ⟨hb,eqn⟩ := model_eq_sample hp tube buffer height time hl; exact ⟨_,hb,eqn⟩

theorem site_of_common {dim : ℕ} {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) (hp : 0 < param)
    {left right : Field ℝ} {first second : ℝ × ℝ} (hl : first ∈ signedStrip) (hr : second ∈ signedStrip)
    (bl : |uncurry left first| ≤ 1/2^18) (br : |uncurry right second| ≤ 1/2^18) {point : Sphere (dim+5)}
    (mem : point ∈ meridianOrbit dim (uncurry (model param sectionMap left) first))
    (other : point ∈ meridianOrbit dim (uncurry (model param sectionMap right) second)) : first = second := by
  obtain ⟨ax,unit,rot,eqn⟩ := mem
  obtain ⟨next,unit',spin,eqn'⟩ := other
  have le := FoldedOrbitChordTransfer.section_chord_le unit unit' rot spin (ordered buffer hp left first.1 hl.2 bl)
    (ordered buffer hp right second.1 hr.2 br) (axis_pos hp first.1).le (axis_pos hp second.1).le
  have eqPlace : PhysicalChamberOrbitChords.placed rot ax _ = PhysicalChamberOrbitChords.placed spin next _ := eqn.symm.trans eqn'
  simp only [uncurry] at eqPlace
  rw [eqPlace,dist_self] at le
  exact same_site buffer hp hl.2 hr.2 bl br (dist_le_zero.mp le)

def readAxis {dim : ℕ} (point : Sphere (dim+5)) := ‖(FoldedBindingAmbient.targetCoords dim point.val).1‖

theorem read_continuous (dim : ℕ) : Continuous (readAxis (dim := dim)) :=
  (((FoldedBindingAmbient.targetCoords dim).continuous.comp continuous_subtype_val).fst).norm

theorem read_orbit {dim : ℕ} (hp : 0 < param) (sectionMap : Field (Vec 4)) (height : Field ℝ) {site : ℝ × ℝ} {point : Sphere (dim+5)}
    (member : point ∈ meridianOrbit dim (uncurry (model param sectionMap height) site)) : readAxis point = axis param site.1 := by
  obtain ⟨ax,unit,rot,eqn⟩ := member
  change point.val = PhysicalFoldedBlockTests.placed rot ax _ at eqn
  rw [readAxis,eqn,PhysicalFoldedBlockTests.placed_blocks, norm_smul,unit,mul_one,Real.norm_eq_abs]
  exact abs_of_pos (axis_pos hp _)

private theorem reflect_insert (rad axial : ℝ) (angular : Vec 3) :
    FoldedLogMeridianModel.insert (rad • FoldedOrbitGapReflection.mirror angular,axial) =
      FoldedLabelReflection.mirror (FoldedLogMeridianModel.insert (rad • angular,axial)) := by
  rw [show FoldedOrbitGapReflection.mirror angular = !₂[angular 0,-angular 1,-angular 2] from rfl]
  ext i; fin_cases i <;> simp [FoldedLogMeridianModel.insert,FoldedLabelReflection.mirror,PiLp.smul_apply]

private theorem reflect_lift (param : ℝ) (angular : Field (Vec 3)) (site : ℝ × ℝ)
    (eqn : angular site.1 (-site.2) = FoldedOrbitGapReflection.mirror (angular site.1 site.2)) :
    uncurry (lift param angular) (flip site) = FoldedLabelReflection.mirror (uncurry (lift param angular) site) :=
  (congrArg (fun value : Vec 3 => FoldedLogMeridianModel.insert (radius param site.1 • value,axis param site.1)) eqn).trans
    (reflect_insert ..)

theorem reflected_model (data : MovingData) (rows : BandRows) (param : ℝ) {height : Field ℝ}
    (signed : ∀ time label, label ∈ labels → height time (-label) = -height time label) {site : ℝ × ℝ} (member : site ∈ signedStrip) :
    uncurry (model param (roundSection data rows) height) (flip site) = FoldedLabelReflection.mirror (uncurry (model param (roundSection data rows) height) site) := by
  let points := sectionSlice (roundSection data rows)
  have rayEq : ray points height site.1 (-site.2) = FoldedOrbitGapReflection.mirror (ray points height site.1 site.2) := by
    unfold ray; rw [signed _ _ member.2]; exact FoldedEndpointSignedGraph.parallel_reflect data rows _ _ _
  exact reflect_lift param (ray points height) site rayEq

theorem sigma_mem {dim : ℕ} (point : Sphere (dim+5)) {sample : Vec 4} (member : point ∈ meridianOrbit dim sample) :
    sigma point ∈ meridianOrbit dim (FoldedLabelReflection.mirror sample) := by
  obtain ⟨ax,unit,rot,eqn⟩ := member
  obtain ⟨reorder,heq⟩ := FoldedReflectionBinding.reflected_meridian ax sample
  refine ⟨ax,unit,rot * reorder,?_⟩
  change reflection dim point.val = _
  rw [eqn,Polar.reflection_act,heq,Polar.act_act,one_mul]

end Cartan.FoldedLogOrbitPatches

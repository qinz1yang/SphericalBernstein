import Cartan.Lib.FoldedLogOrbitPatches
import Cartan.Lib.FoldedShortAngularCover
import Cartan.Lib.FoldedSmoothRowParallelWeight
import Cartan.Lib.PhysicalGraphPlacement

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

set_option maxHeartbeats 1800000

namespace Cartan.FoldedAngularRayIsolation

open Folded SharpContinuation FoldedCenterPreparation FoldedShortAngularCover FoldedLogMeridianModel
open FoldedLogOrbitPatches FoldedAngularSpliceAssembly

variable {dim : ℕ} {moving : MovingData} {rows : BandRows}
local notation "sectionMap" => roundSection moving rows
local notation "param" => parameter dim

theorem sample_model (hp : 0 < param) (tube : BufferedTube moving param) (buffer : SectionBuffer sectionMap)
    {time label : ℝ} (valid : label ∈ labels) (height : Field ℝ) :
    sample param sectionMap time label (height time label) = model param sectionMap height time label := by
  have eqn := (model_eq_sample hp tube buffer (0 : Field ℝ) time valid).2
  have axial : center param sectionMap time label 2 = FoldedLogMeridianWeights.axis param time := by
    change dilatedSection param sectionMap (sectionBeta sectionMap time label) label 2 = _
    exact (congrArg (fun point : Vec 4 => point 2) eqn).symm
  have radiusEq : √(1 - (center param sectionMap time label 2)^2) = FoldedLogMeridianWeights.radius param time := by
    rw [axial,show 1 - (FoldedLogMeridianWeights.axis param time)^2 = (FoldedLogMeridianWeights.radius param time)^2 by
      linarith only [FoldedLogMeridianWeights.unit_weights hp time], Real.sqrt_sq (FoldedLogMeridianWeights.radius_pos hp time).le]
  rw [axial] at radiusEq
  ext index
  fin_cases index <;> simp [sample, model, lift, ray, FoldedLogMeridianModel.insert, radiusEq, axial, PiLp.smul_apply]

theorem sample_smooth (time label : ℝ) : ContDiff ℝ ∞ (sample param sectionMap time label) := by
  apply (contDiff_piLp 2).mpr
  intro index
  fin_cases index <;> simp [sample,parallelSlice,PiLp.smul_apply] <;> fun_prop

theorem orbit_witness (vector : Vec dim) (unit : ‖vector‖ = 1) (mer : Vec 4) (length : ‖mer‖ = 1) :
    ∃ point : Sphere (dim+5), point.val = meridianPoint vector mer ∧ point ∈ meridianOrbit dim mer := by
  let place := PhysicalGraphPlacement.meridian vector unit
  exact ⟨⟨_,mem_sphere_zero_iff_norm.mpr ((place.norm_map mer).trans length)⟩,rfl,vector,unit,1,
    (FoldedOrbitSymmetries.act_identity (meridianPoint vector mer)).symm⟩

theorem sample_mem_orbit (hp : 0 < param) (tube : BufferedTube moving param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer sectionMap) {time label : ℝ} (valid : label ∈ labels) (vector : Vec dim) (unit : ‖vector‖ = 1)
    (amount : ℝ) : ∃ point : Sphere (dim+5), point.val = meridianPoint vector (sample param sectionMap time label amount) ∧
      point ∈ meridianOrbit dim (model param sectionMap (fun _ _ => amount) time label) := by
  let height : Field ℝ := fun _ _ => amount
  have eqn := sample_model (dim := dim) hp tube buffer (time := time) valid height
  have length := model_unit hp tube regular buffer height (time,label) ⟨trivial,valid⟩
  simp only [uncurry] at length
  obtain ⟨point,placed,orbit⟩ := orbit_witness vector unit (model param sectionMap height time label) length
  change sample param sectionMap time label amount = _ at eqn
  refine ⟨point,placed.trans (congrArg (meridianPoint vector) eqn.symm),orbit⟩

theorem height_of_orbit (hp : 0 < param) (tube : BufferedTube moving param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer sectionMap) {surface : Set (Sphere (dim+5))} {height : Field ℝ}
    (pres : Presentation dim sectionMap surface height) {ray : Field ℝ} {site : ℝ × ℝ} (valid : site.2 ∈ labels)
    (small : |uncurry ray site| ≤ 1/2^18) {point : Sphere (dim+5)} (inside : point ∈ surface)
    (onRay : point ∈ meridianOrbit dim (uncurry (model param sectionMap ray) site)) : uncurry ray site = uncurry height site := by
  let time := site.1
  let label := site.2
  let amount := uncurry ray site
  let field := model param sectionMap height
  let key := FoldedLogMeridianWeights.axis param
  let slab := Icc (time-1) (time+1) ×ˢ labels
  let hood := readAxis (dim := dim) ⁻¹' Ioo (key (time-1)) (key (time+1))
  have mono := FoldedLogMeridianWeights.axis_strictMono hp
  have sub : slab ⊆ signedStrip := fun _ hit => ⟨trivial,hit.2⟩
  have closed : IsClosed (orbits dim field slab) := (compact_orbits dim (isCompact_Icc.prod isCompact_Icc)
    ((model_continuous hp tube regular buffer pres.continuousHeight).mono sub)
    (fun site hit => model_unit hp tube regular buffer height site (sub hit))).isClosed
  have cut : hood ∩ orbits dim field signedStrip ⊆ orbits dim field slab := by
    rintro target ⟨inH,site,hs,mem⟩
    change readAxis target ∈ Ioo _ _ at inH
    rw [read_orbit (site := site) (point := target) hp sectionMap height mem] at inH
    exact ⟨site,⟨⟨(mono.lt_iff_lt.mp inH.1).le,(mono.lt_iff_lt.mp inH.2).le⟩,hs.2⟩,mem⟩
  have near : point ∈ hood := by
    change readAxis point ∈ Ioo _ _
    have read := read_orbit (site := site) (point := point) hp sectionMap ray onRay
    change readAxis point = key time at read
    rw [read]
    exact ⟨mono (by linarith),mono (by linarith)⟩
  rw [← pres.image, graph_closure hp tube buffer] at inside
  have limit := (isOpen_Ioo.preimage (read_continuous dim)).inter_closure (t := orbits dim field signedStrip) ⟨near,inside⟩
  obtain ⟨other,hs,mem⟩ := closure_minimal cut closed limit
  have broad := (pres.jet.1 other.1 other.2 hs.2).trans (by norm_num : (1:ℝ)/2^23 ≤ 1/2^18)
  obtain ⟨ax,unitAx,rotation,firstEq⟩ := onRay
  obtain ⟨next,unitNext,spin,nextEq⟩ := mem
  simp only [uncurry,field] at firstEq nextEq
  have le := FoldedOrbitChordTransfer.section_chord_le unitAx unitNext rotation spin
    (ordered buffer hp ray time valid small) (ordered buffer hp height other.1 hs.2 broad)
    (FoldedLogMeridianWeights.axis_pos hp time).le (FoldedLogMeridianWeights.axis_pos hp other.1).le
  have same : PhysicalChamberOrbitChords.placed rotation ax (model param sectionMap ray time label) =
    PhysicalChamberOrbitChords.placed spin next (model param sectionMap height other.1 other.2) := firstEq.symm.trans nextEq
  have identical := dist_le_zero.mp (le.trans_eq (dist_eq_zero.mpr same))
  have siteEq : site = other := same_site (first := site) (second := other) (left := ray) (right := height) buffer hp valid hs.2 small broad (by simpa only [uncurry,time,label] using identical)
  subst other
  have projected := congrArg FoldedSlice.nonaxial identical
  have back (angular : Vec 3) (axial : ℝ) : FoldedSlice.nonaxial (FoldedLogMeridianModel.insert (angular,axial)) = angular := by
    ext index; fin_cases index <;> rfl
  simp only [model,lift,back] at projected
  have eqn := (smul_right_injective (Vec 3) (FoldedLogMeridianWeights.radius_pos hp time).ne') projected
  change parallelSlice _ time label amount = parallelSlice _ time label (height time label) at eqn
  rw [FoldedInteriorAngularChart.parallel_at_logSquare] at eqn
  have ht := FoldedSlice.targetLevel_mem time
  exact congrArg Prod.snd (buffer.injective _ ⟨ht.1.le,ht.2⟩ (x₁ := (label,amount)) (x₂ := (label,height time label))
    ⟨valid,abs_le.mp small⟩ ⟨valid,abs_le.mp broad⟩ eqn)

theorem height_of_sample (hp : 0 < param) (tube : BufferedTube moving param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer sectionMap) {surface : Set (Sphere (dim+5))} {height : Field ℝ}
    (pres : Presentation dim sectionMap surface height) {time label amount : ℝ} (valid : label ∈ labels)
    (small : |amount| ≤ 1/2^18) (vector : Vec dim) (unit : ‖vector‖ = 1)
    (hit : meridianPoint vector (sample param sectionMap time label amount) ∈ Round.inSpace surface) : amount = height time label := by
  obtain ⟨point,eqn,orbit⟩ := sample_mem_orbit (dim := dim) hp tube regular buffer (time := time) valid vector unit amount
  obtain ⟨other,otherMem,eqOther⟩ := hit
  have ident : point = other := Subtype.ext (eqn.trans eqOther.symm)
  have onBase : point ∈ surface := ident ▸ otherMem
  apply height_of_orbit hp tube regular buffer pres (ray := fun _ _ => amount) (site := (time,label)) valid small onBase
  simpa only [uncurry] using orbit

theorem angular_pair_pos (hp : 0 < param) (tube : BufferedTube moving param) (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer sectionMap) {height : Field ℝ} (smooth : ChamberSmooth height) {time label : ℝ}
    (inside : label ∈ Ioo (0 : ℝ) (Real.pi/6)) (bound : |height time label| ≤ 1/2^23) :
    0 < inner ℝ (deriv (sample param sectionMap time label) (height time label))
      (compactNormal (physicalAngularGraph param sectionMap height) (sectionBeta sectionMap time label) label) := by
  have valid : label ∈ labels := ⟨by linarith [inside.1, Real.pi_pos],inside.2.le⟩
  have broad := bound.trans (by norm_num : (1:ℝ)/2^23 ≤ 1/2^18)
  have eqn := FoldedSmoothRowParallelWeight.signed_density_eq_weight hp tube (fun band => (cap band).1) buffer time label inside height smooth bound
  have positive : 0 < FoldedContactNormalVariation.parallelWeight param sectionMap time label (height time label) := by
    unfold FoldedContactNormalVariation.parallelWeight
    apply mul_pos _ (FoldedBufferedVolumeRatio.ratio_positive moving tube rows cap buffer time label _ inside broad)
    have rad := FoldedSpliceRadius.center_radius moving hp tube rows buffer time (Ioo_subset_Icc_self inside)
    change 0 < √(1 - (center param sectionMap time label 2)^2)
    change 1 - (center param sectionMap time label 2)^2 = _ at rad
    rw [rad]; positivity
  rw [← eqn] at positive
  obtain ⟨lower,pos,stretch⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have gaps (amount : ℝ) (small : |amount| ≤ 1/2^18) (index : Fin 3) :
      0 < sliceGap (parallelSlice (sectionSlice sectionMap) time label amount) index :=
    (mul_pos pos (FoldedBufferedVolumeRatio.source_gap_positive inside index)).trans_le ((stretch time label amount valid small).2 index)
  have plain (index : Fin 3) : 0 < sliceGap (sectionSlice sectionMap time label) index := by simpa [parallelSlice] using gaps 0 (by norm_num) index
  have rate := FoldedLogMeridianWeights.rate_pos hp time
  have weight := CylinderTailWeight.weight_pos hp.le time
  have cosPos : 0 < Real.cos (3 * label) := Real.cos_pos_of_mem_Ioo ⟨by linarith [inside.1,Real.pi_pos],by linarith [inside.2]⟩
  have density : 0 ≤ contactDensity (sectionSlice sectionMap) param time label (height time label)
      (derivAxis 0 height time label) (derivAxis 1 height time label) := by
    unfold contactDensity
    exact mul_nonneg (mul_nonneg (div_nonneg weight.le rate.le) (Real.sqrt_nonneg _))
      (Finset.prod_nonneg (fun index _ => (gaps _ broad index).le))
  have jac : 0 ≤ (measureSlice (sectionSlice sectionMap) param time label).jac :=
    div_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun index _ => (plain index).le))) cosPos.le
  exact pos_of_mul_pos_right positive (div_nonneg density (mul_nonneg (mul_nonneg (div_nonneg weight.le rate.le) cosPos.le) jac))

end Cartan.FoldedAngularRayIsolation

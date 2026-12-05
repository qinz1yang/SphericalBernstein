import Cartan.Lib.FoldedSpliceChamberFibres
import Cartan.Lib.FoldedEndpointGraphChart
import Cartan.Lib.FoldedChamberAreaPath
import Cartan.Lib.CylinderChamberDensity

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

set_option maxHeartbeats 1800000

namespace Cartan.FoldedTestPackedPath

open Folded FoldedCenterPreparation FoldedSquareInverse FoldedSignedAxialSlice FoldedSignedParallelCoordinates
open FoldedPhysicalParallelCoordinates FoldedAngularReflectionLaw FoldedSpliceChamberFibres
open FoldedEndpointRadialWeights FoldedEndpointGraphChart SharpContinuation

abbrev Site := ℝ × ℝ

def reflectSite (site : Site) : Site := (site.1, -site.2)

def speed (test : chamberTests) (site : Site) := test.val site - test.val (reflectSite site)

def sites (test : chamberTests) := tsupport test.val ∪ reflectSite '' tsupport test.val

theorem sites_compact (test : chamberTests) : IsCompact (sites test) :=
  (CylinderChamberDensity.test_properties test).2.1.union
    ((CylinderChamberDensity.test_properties test).2.1.image (continuous_fst.prodMk continuous_snd.neg))

theorem sites_interior {test : chamberTests} {site : Site} (member : site ∈ sites test) :
    site.2 ∈ Ioo (0 : ℝ) (Real.pi/6) ∨ -site.2 ∈ Ioo (0 : ℝ) (Real.pi/6) := by
  rcases member with pos | ⟨other, neg, rfl⟩
  · exact Or.inl ((CylinderChamberDensity.test_properties test).2.2 pos).2
  · exact Or.inr (by simpa only [reflectSite, neg_neg] using ((CylinderChamberDensity.test_properties test).2.2 neg).2)

theorem interior_label {label : ℝ} (inter : label ∈ Ioo (0 : ℝ) (Real.pi/6) ∨ -label ∈ Ioo (0 : ℝ) (Real.pi/6)) :
    label ∈ Ioo (-(Real.pi/6)) (Real.pi/6) := by
  rcases inter with ⟨lo,hi⟩ | ⟨lo,hi⟩ <;> constructor <;> linarith [Real.pi_pos]

theorem speed_zero {test : chamberTests} {site : Site} (outside : site ∉ sites test) : speed test site = 0 := by
  have pos : site ∉ tsupport test.val := fun h => outside (Or.inl h)
  have neg : reflectSite site ∉ tsupport test.val := fun h => outside (Or.inr ⟨_, h, by simp [reflectSite]⟩)
  simp [speed, image_eq_zero_of_notMem_tsupport pos, image_eq_zero_of_notMem_tsupport neg]

theorem speed_smooth (test : chamberTests) : ContDiff ℝ ∞ (speed test) :=
  (CylinderChamberDensity.test_properties test).1.sub
    ((CylinderChamberDensity.test_properties test).1.comp (contDiff_fst.prodMk contDiff_snd.neg))

def input (height : Field ℝ) (site : Site) : Parameter := (timeAxis site.1, site.2, uncurry height site)

def meridian (data : MovingData) (rows : BandRows) (param : ℝ) (height : Field ℝ) (site : Site) :=
  packedChart data rows param (input height site)

theorem axis_inside (time : ℝ) : timeAxis time ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.sqrt_pos.mpr (logSquare_mem time).1, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using (logSquare_mem time).2)⟩

theorem axis_smooth : ContDiff ℝ ∞ timeAxis := by
  have smooth : ContDiff ℝ ∞ logSquare := by unfold logSquare FoldedSlice.targetLevel; fun_prop (disch := intro x; positivity)
  exact smooth.sqrt (fun time => (logSquare_mem time).1.ne')

theorem log_axis (time : ℝ) : logRadius (timeAxis time) = time := by
  have expPos := Real.exp_pos (2*time)
  have expSq : (Real.exp time)^2 = Real.exp (2*time) := by rw [two_mul,Real.exp_add,pow_two]
  have sq := timeAxis_sq time
  change timeAxis time ^ 2 = Real.exp (2*time) / (1+Real.exp (2*time)) at sq
  have ds : 0 < 1 - timeAxis time ^ 2 := by linarith [timeAxis_sq time,(logSquare_mem time).2]
  have eq : timeAxis time / √(1-timeAxis time ^ 2) = Real.exp time := by
    apply (sq_eq_sq₀ (div_nonneg (axis_inside time).1.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le).mp
    rw [div_pow, Real.sq_sqrt ds.le, expSq, div_eq_iff ds.ne']
    linear_combination (eq_div_iff (by positivity : 1+Real.exp (2*time) ≠ 0)).mp sq
  rw [logRadius,eq,Real.log_exp]

theorem axis_log {value : ℝ} (inside : value ∈ Ioo (0:ℝ) 1) : timeAxis (logRadius value) = value := by
  have ds : 0 < 1-value^2 := by nlinarith [mul_pos (sub_pos.mpr inside.2) (by linarith [inside.1] : 0 < 1+value)]
  have ex : Real.exp (2*logRadius value) = value^2 / (1-value^2) := by
    rw [two_mul,Real.exp_add,logRadius,Real.exp_log (div_pos inside.1 (Real.sqrt_pos.mpr ds)),← sq, div_pow, Real.sq_sqrt ds.le]
  apply (sq_eq_sq₀ (axis_inside _).1.le inside.1.le).mp
  rw [timeAxis_sq,logSquare,FoldedSlice.targetLevel,ex]
  field_simp; ring

theorem graph_eq {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (buffer : SectionBuffer (roundSection data rows)) (height : Field ℝ) {beta label : ℝ}
    (hb : beta ∈ Ioo (0:ℝ) (Real.pi/2)) (hl : label ∈ labels) :
    let value := roundSection data rows beta label 2
    physicalAngularGraph param (roundSection data rows) height beta label = meridian data rows param height (logRadius value,label) := by
  let sectionMap := roundSection data rows
  let value := sectionMap beta label 2
  have inside := source_entry buffer hb hl
  have bound : value ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr inside.2) (by linarith [inside.1] : 0 < 1+value)]
  have actual := dilated_coordinate positive sectionMap beta label (FoldedMeridianUndilation.roundSection_unit data rows tube hl) bound
  have angular := FoldedInteriorAngularChart.parallel_at_logSquare sectionMap (logRadius value)
  have square : logSquare (logRadius value) = value^2 := by rw [← timeAxis_sq, axis_log inside]
  change physicalAngularGraph param sectionMap height beta label = _
  dsimp only [physicalAngularGraph,meridian,packedChart,input,uncurry,pack,chart,Prod.fst,Prod.snd]
  change _ = !₂[_,_,_,_]
  rw [show Real.log (sectionMap beta label 2 / √(1-sectionMap beta label 2 ^ 2)) = logRadius value from rfl,
    actual,axis_log inside,angular,parallel_at_square,square]

theorem sample_beta {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (buffer : SectionBuffer (roundSection data rows)) (height : Field ℝ) (site : Site)
    (hl : site.2 ∈ labels) : ∃ beta ∈ Ioo (0:ℝ) (Real.pi/2), physicalAngularGraph param (roundSection data rows) height beta site.2 =
      meridian data rows param height site := by
  obtain ⟨valid,pos,square⟩ := sectionBeta_facts buffer site.1 hl
  have eq := (sq_eq_sq₀ pos.le (axis_inside site.1).1.le).mp (square.trans (timeAxis_sq site.1).symm)
  exact ⟨_,valid,by rw [graph_eq positive tube buffer height valid hl,eq,log_axis]⟩

private theorem packed_regular {points : Field (Vec 3)} {param : ℝ} (positive : 0 < param) (p : Parameter)
    (bound : p.1 ^ 2 < 1) (sm : ContDiffAt ℝ ∞ (uncurry points) (p.1,p.2.1))
    (un : ∀ z, ‖points p.1 z‖ = 1) (speedAt : deriv (points p.1) p.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (pack param ∘ chart points) p := by
  have fixed : ContDiffAt ℝ ∞ (points p.1) p.2.1 := sm.comp (f := fun z : ℝ => (p.1,z)) p.2.1 (contDiffAt_const.prodMk contDiffAt_id)
  have cn := FoldedMeridianFrenet.cross_ne_zero (un p.2.1)
    (FoldedMeridianFrenet.perp_unit_of_germ (fixed.differentiableAt (by simp)) (.of_forall un)) speedAt
  exact (FoldedPhysicalCenterFrame.pack_smooth positive (p := chart points p) bound).comp p
    (FoldedSignedParallelCoordinates.chart_smooth (points := points) p.1 p.2.1 p.2.2 sm cn)

theorem packed_smooth {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {p : Parameter} (bound : p.1 ^ 2 < 1) (hl : p.2.1 ∈ labels) : ContDiffAt ℝ ∞ (packedChart data rows param) p := by
  exact packed_regular (points := signedAngular data rows) positive p bound
    (signedAngular_smooth tube rows cap buffer bound p.2.1) (angular_unit tube rows cap buffer bound)
    (speed_signed buffer bound hl)

theorem meridian_unit {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (height : Field ℝ) (site : Site) (hl : site.2 ∈ labels) : ‖meridian data rows param height site‖ = 1 := by
  obtain ⟨beta,hb,eq⟩ := sample_beta positive tube buffer height site hl
  rw [← eq]; exact unit_sample positive tube (fun band => (cap band).1) buffer height hb hl

theorem meridian_axis {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param)
    (height : Field ℝ) (site : Site) : meridian data rows param height site 2 ∈ Ioo (0:ℝ) 1 := by
  have small := (timeAxis_sq site.1).trans_lt (logSquare_mem site.1).2
  change coordinate param (timeAxis site.1) ∈ _
  have pos := div_pos (axis_inside site.1).1 (denominator_pos positive small)
  exact ⟨pos, by nlinarith [coordinate_sq_lt positive small]⟩

theorem meridian_gaps {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param)
    (buffer : SectionBuffer (roundSection data rows)) (height : Field ℝ) (site : Site) (hl : site.2 ∈ labels)
    (size : |uncurry height site| ≤ 1/2^18) (idx : Fin 3) :
    0 ≤ gap (meridian data rows param height site).ofLp idx ∧
      ((site.2 ∈ Ioo (0:ℝ) (Real.pi/6) ∨ -site.2 ∈ Ioo (0:ℝ) (Real.pi/6)) →
        0 < gap (meridian data rows param height site).ofLp idx) := by
  let pos := input height site
  have bound : pos.1^2 < 1 := (timeAxis_sq site.1).trans_lt (logSquare_mem site.1).2
  obtain ⟨lower,lowerPos,estimate⟩ := FoldedClosedAngularGaps.gap_lower buffer
  have est := estimate pos bound hl size idx
  have transfer (m : Vec 4) : gap m.ofLp idx = FoldedGapSpectralRecovery.planeGap m idx := by fin_cases idx <;> rfl
  have eq : gap (meridian data rows param height site).ofLp idx =
    FoldedClosedPhysicalTrace.radial param pos.1 * FoldedClosedAngularGaps.rawGap data rows idx pos :=
    (transfer (packedChart data rows param pos)).trans (packed_gap data rows param pos idx)
  have radiusPos : 0 < FoldedClosedPhysicalTrace.radial param pos.1 := Real.sqrt_pos.mpr (sub_pos.mpr (coordinate_sq_lt positive bound))
  rw [eq]
  refine ⟨mul_nonneg radiusPos.le ((mul_nonneg lowerPos.le (FoldedBufferSampleRecovery.source_gap_nonneg hl idx)).trans est), ?_⟩
  intro inter
  have gapPos : 0 < FoldedSquareTube.sourceGap site.2 idx := by
    rcases inter with first | second
    · exact FoldedBufferedVolumeRatio.source_gap_positive first idx
    · rw [← neg_neg site.2,FoldedOrbitGapReflection.source_neg]; exact FoldedBufferedVolumeRatio.source_gap_positive second _
  exact mul_pos radiusPos ((mul_pos lowerPos gapPos).trans_le est)

end Cartan.FoldedTestPackedPath

import Cartan.Lib.FoldedPreparedContactCalculus
import Cartan.Lib.FoldedPrescribedEnergyTests
import Cartan.Proof.folded_contact_euler_normal_speed
import Cartan.Proof.folded_parallel_signed_speed_density
import Cartan.Proof.folded_prescribed_trace_volume_balance

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.FoldedOrientedWeakEnergy

open Folded SharpContinuation FoldedCenterPreparation FoldedEnergyTesting FoldedPrescribedVolumePairing
open FoldedGatedEnergyIntegrability FoldedContactWeakVariation FoldedContactNormalVariation

theorem trace_abs_change {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) {rows : BandRows} (caps : SmoothCapRows (fittedRows moving (parameter dim)) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {force : Vec (dim + 6) → ℝ} {time : ℝ} (interval : time ∈ Icc (0:ℝ) 1)
    {map : SphereMap dim} {height : Field ℝ} (solution : Solution dim (roundSection moving rows) force time map height)
    (jet : ClosedJet (parameter dim) (roundSection moving rows) height) {axis : Vec dim} (unit : ‖axis‖ = 1)
    {site : ℝ × ℝ} (inside : site.2 ∈ Ioo (0:ℝ) (Real.pi/6)) :
    let sectionMap := roundSection moving rows
    let trace := contactTrace (sectionSlice sectionMap) (parameter dim)
    |trace height site.1 site.2 - (1-time) * trace 0 site.1 site.2| = (1-time) *
      |volumeError (parameter dim) sectionMap force axis (BindingCayleyColumns.center site.1 site.2 (height site.1 site.2))| := by
  let sectionMap := roundSection moving rows
  let param := parameter dim
  let weight := parallelWeight param sectionMap site.1 site.2
  let physical := fun field => graphTrace dim sectionMap field site.1 site.2
  let err := volumeError param sectionMap force axis (BindingCayleyColumns.center site.1 site.2 (height site.1 site.2))
  obtain ⟨sign,signUnit,speed⟩ := Proof.folded_parallel_signed_speed_density moving dim dimension tube rows caps buffer site.1 site.2 inside
  have comparison (field : Field ℝ) (regular : ChamberSmooth field) (small : |field site.1 site.2| ≤ 1/2^23) :
      contactTrace (sectionSlice sectionMap) param field site.1 site.2 = sign * (weight (field site.1 site.2) * physical field) := by
    rw [Proof.folded_contact_euler_normal_speed moving dim dimension tube rows caps buffer field regular site.1 site.2 inside small,
      speed field regular small,mul_assoc]
  have graph := comparison height solution.smoothHeight (jet.1 _ _ ⟨by linarith [inside.1,Real.pi_pos],inside.2.le⟩)
  have center := comparison 0 contDiffOn_const (by norm_num)
  have balance : weight (height site.1 site.2) * physical height = (1-time) * (err + weight 0 * physical 0) :=
    Proof.folded_prescribed_trace_volume_balance moving dim dimension tube rows buffer force time map height solution axis unit site.1 site.2 inside
  dsimp only
  rw [graph,center,balance]
  change |sign * ((1-time) * (err + weight 0 * physical 0)) - (1-time) * (sign * (weight 0 * physical 0))| = _
  rw [show sign * ((1-time) * (err + weight 0 * physical 0)) - (1-time) * (sign * (weight 0 * physical 0)) =
    sign * (1-time) * err by ring,abs_mul,abs_mul,signUnit,one_mul,abs_of_nonneg (sub_nonneg.mpr interval.2)]

theorem weak_residual : Spec.folded_prescription_weak_test_residual := by
  intro moving dim dimension param tube cylinder
  obtain ⟨cutoff,cutoffPos,buffered⟩ := FoldedPrescribedEnergyTests.fine_sectionBuffer moving dim dimension tube
  refine ⟨cutoff,cutoffPos,?_⟩
  intro rows force prepared sectionMap small time interval map height solution jet test unitTest
  have buffer := buffered rows force prepared
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(prepared.1 band).1,(prepared.1 band).2.1⟩
  have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  let axis := Round.axis (⟨0,by omega⟩ : Fin dim)
  have axisUnit : ‖axis‖ = 1 := by simp [axis,Round.axis]
  let points := sectionSlice sectionMap
  let term := fun (field : Field ℝ) (site : ℝ × ℝ) => sliceMass param sectionMap site * contactTrace points param field site.1 site.2 * test.val site
  have gated : ∀ site ∈ chamber, |height site.1 site.2| ≤ 1 / 2 ^ 18 := fun site inside =>
    (jet.1 site.1 site.2 ⟨by linarith [inside.2.1,Real.pi_pos],inside.2.2.le⟩).trans (by norm_num)
  obtain ⟨intHeight,atHeight⟩ := contactTrace_test_integral positive buffer
    (FoldedPreparedContactCalculus.prepared_regular positive tube caps buffer solution.smoothHeight gated) test
  obtain ⟨intZero,atZero⟩ := contactTrace_test_integral positive buffer (height := 0)
    (FoldedPreparedContactCalculus.prepared_regular positive tube caps buffer contDiffOn_const (by intros; norm_num)) test
  change Integrable (term height) stripMeasure at intHeight
  change Integrable (term 0) stripMeasure at intZero
  change firstVariation param sectionMap height test = -∫ site, term height site ∂stripMeasure at atHeight
  change firstVariation param sectionMap 0 test = -∫ site, term 0 site ∂stripMeasure at atZero
  let pairing := fun site => term height site - (1-time) * term 0 site
  have domination : ∀ᵐ site ∂stripMeasure, |pairing site| ≤ |prescribedPairing sectionMap force axis height (testField test) site| := by
    filter_upwards [ae_interior] with site inside
    have equation := trace_abs_change dimension tube caps buffer interval solution jet axisUnit inside
    have eqn : pairing site = sliceMass param sectionMap site * (contactTrace points param height site.1 site.2 -
      (1-time) * contactTrace points param 0 site.1 site.2) * test.val site := by dsimp only [pairing,term]; ring
    rw [eqn,abs_mul,abs_mul,equation]
    change _ ≤ |sliceMass param sectionMap site * _ * test.val site|
    rw [abs_mul,abs_mul]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ interval.1)
  have bound := dominated_volumePairing_bound prepared buffer positive.le small axisUnit jet (testField test)
    (gated_integrable positive tube cylinder caps buffer solution.smoothHeight jet)
    (test_integrable positive.le tube (fun band => (caps band).1) buffer test) domination
  have integ : (∫ site, pairing site ∂stripMeasure) = (∫ site, term height site ∂stripMeasure) - (1-time) * ∫ site, term 0 site ∂stripMeasure := by
    rw [← integral_const_mul,← integral_sub intHeight (intZero.const_mul (1-time))]
  rw [atHeight,atZero,show -(∫ site, term height site ∂stripMeasure) - (1-time) * -(∫ site, term 0 site ∂stripMeasure) =
    -((∫ site, term height site ∂stripMeasure) - (1-time) * ∫ site, term 0 site ∂stripMeasure) by ring,abs_neg,← integ]
  exact bound.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg _) unitTest) (by norm_num))

end Cartan.FoldedOrientedWeakEnergy

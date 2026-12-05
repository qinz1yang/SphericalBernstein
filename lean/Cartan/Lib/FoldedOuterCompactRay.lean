import Cartan.Lib.FoldedOuterMeridian
import Cartan.Lib.AxialFaceSignedTube
import Cartan.Lib.FoldedSheetOrbitLocalization
import Cartan.Lib.FoldedBoundedRadiusHeight
import Cartan.Lib.FoldedHeightWallExtension
import Cartan.Lib.FoldedRadiusHeightGluing

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Cartan.FoldedOuterCompactRay

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Folded SharpContinuation FoldedCenterPreparation FoldedOuterMeridian
open FoldedAngularSpliceAssembly FoldedAngularReflectionLaw FoldedAxialRadiusDerivatives
open FoldedPhysicalParallelCoordinates FoldedLogOrbitPatches

abbrev Site := ℝ × ℝ
abbrev width : ℝ := 1 / 2 ^ 18

def coords (point : Site × ℝ) : FoldedSignedParallelCoordinates.Parameter :=
  (compactAxis point.1.1, point.1.2, point.2)

def mer (moving : MovingData) (rows : BandRows) (param : ℝ) (point : Site × ℝ) : Vec 4 :=
  packedChart moving rows param (coords point)

variable {moving : MovingData} {rows : BandRows} {dim : ℕ} {param : ℝ}

theorem mer_smooth (positive : 0 < param) (tube : BufferedTube moving param)
    (cap : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    {point : Site × ℝ} (hl : point.1.2 ∈ labels) : ContDiffAt ℝ ∞ (mer moving rows param) point := by
  apply (FoldedTestPackedPath.packed_smooth positive tube cap buffer (p := coords point)
    (compactAxis_lt _) hl).comp
  unfold coords compactAxis
  fun_prop (disch := positivity)

theorem mer_model (positive : 0 < param) (tube : BufferedTube moving param)
    (buffer : SectionBuffer (roundSection moving rows)) (height : Field ℝ) (logq : ℝ)
    {label : ℝ} (hl : label ∈ labels) :
    mer moving rows param ((Real.exp logq,label),height logq label) =
      FoldedLogMeridianModel.model param (roundSection moving rows) height logq label := by
  have same : compactAxis (Real.exp logq) = timeAxis logq := by
    simpa using AxialFaceSignedTube.time_parameter (Real.exp_pos logq)
  obtain ⟨hb',eqn'⟩ := FoldedLogMeridianModel.model_eq_sample positive tube buffer height logq hl
  obtain ⟨_,pos,square⟩ := FoldedSquareInverse.sectionBeta_facts buffer logq hl
  rw [FoldedTestPackedPath.graph_eq positive tube buffer height hb' hl,
    FoldedLogMeridianModel.log_of_level pos square] at eqn'
  change packedChart moving rows param (compactAxis _,label,_) = _
  rw [same]
  exact eqn'.symm

theorem mer_sample (positive : 0 < param) (tube : BufferedTube moving param)
    (buffer : SectionBuffer (roundSection moving rows)) (logq : ℝ) {label : ℝ} (hl : label ∈ labels)
    (amount : ℝ) : mer moving rows param ((Real.exp logq,label),amount) =
      sample param (roundSection moving rows) logq label amount := by
  let height : Field ℝ := fun _ _ => amount
  rw [mer_model positive tube buffer height logq hl]
  rw [(FoldedLogMeridianModel.model_eq_sample positive tube buffer height logq hl).2]
  obtain ⟨_,pos,square⟩ := FoldedSquareInverse.sectionBeta_facts buffer logq hl
  have clock := FoldedLogMeridianModel.log_of_level pos square
  unfold FoldedEndpointRadialWeights.logRadius at clock
  simp only [physicalAngularGraph, sample, FoldedAngularSpliceAssembly.center, clock, height]

private theorem radial_closed {f : Site × ℝ → Vec 4} {rad label amount : ℝ} (hr : 0 ≤ rad)
    (smooth : ∀ value : ℝ, ContinuousAt f ((value,label),amount))
    (unit : ∀ value > (0:ℝ), ‖f ((value,label),amount)‖ = 1) : ‖f ((rad,label),amount)‖ = 1 := by
  let line := fun value : ℝ => ((value,label),amount)
  have hc : Continuous line := (continuous_id.prodMk continuous_const).prodMk continuous_const
  have cc : Continuous (f ∘ line) := continuous_iff_continuousAt.mpr fun value =>
    (smooth value).comp (f := line) (hc.continuousAt (x := value))
  exact closure_minimal (s := Ioi (0:ℝ)) (t := {value | ‖(f ∘ line) value‖ = 1}) unit
    (isClosed_eq cc.norm continuous_const) (by rwa [closure_Ioi])

section

attribute [local irreducible] packedChart

private theorem mer_unit_pos (positive : 0 < param) (tube : BufferedTube moving param)
    (cap : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    {rad label : ℝ} (hr : 0 < rad) (hl : label ∈ labels) (amount : ℝ) :
    ‖mer moving rows param ((rad,label),amount)‖ = 1 := by
  simp only [mer,coords]
  rw [AxialFaceSignedTube.time_parameter hr]
  simpa only [FoldedTestPackedPath.meridian, FoldedTestPackedPath.input, uncurry] using
    FoldedTestPackedPath.meridian_unit positive tube cap buffer (fun _ _ => amount) (Real.log rad,label) hl

theorem mer_unit (positive : 0 < param) (tube : BufferedTube moving param)
    (cap : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    {rad label : ℝ} (hr : 0 ≤ rad) (hl : label ∈ labels) (amount : ℝ) :
    ‖mer moving rows param ((rad,label),amount)‖ = 1 :=
  radial_closed (f := mer moving rows param) (label := label) (amount := amount) (rad := rad) hr
    (fun value => (mer_smooth positive tube cap buffer (point := ((value,label),amount)) hl).continuousAt)
    (fun value pos => mer_unit_pos positive tube cap buffer (rad := value) pos hl amount)

end

theorem orbit_unique (positive : 0 < param) (buffer : SectionBuffer (roundSection moving rows))
    {left right : Site × ℝ} (hl : 0 ≤ left.1.1) (hr : 0 ≤ right.1.1)
    (vl : left.1.2 ∈ labels) (vr : right.1.2 ∈ labels) (sl : |left.2| ≤ width) (sr : |right.2| ≤ width)
    {point : Sphere (dim+5)} (first : point ∈ meridianOrbit dim (mer moving rows param left))
    (second : point ∈ meridianOrbit dim (mer moving rows param right)) : left = right := by
  have lv : FoldedSpliceChamberFibres.Valid (coords left) := ⟨compactAxis_lt _,vl,sl⟩
  have rv : FoldedSpliceChamberFibres.Valid (coords right) := ⟨compactAxis_lt _,vr,sr⟩
  obtain ⟨ax,ua,rot,first⟩ := first
  obtain ⟨bx,ub,spin,second⟩ := second
  have axpos (site : Site × ℝ) (pos : 0 ≤ site.1.1) : 0 ≤ mer moving rows param site 2 := by
    change 0 ≤ compactAxis _ / denominator _ _
    exact div_nonneg (div_nonneg pos (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have bound := FoldedOrbitChordTransfer.section_chord_le ua ub rot spin
    (FoldedSpliceChamberFibres.ordered positive buffer lv) (FoldedSpliceChamberFibres.ordered positive buffer rv)
    (axpos left hl) (axpos right hr)
  have placed : PhysicalChamberOrbitChords.placed rot ax (mer moving rows param left) =
      PhysicalChamberOrbitChords.placed spin bx (mer moving rows param right) := first.symm.trans second
  change dist (mer moving rows param left) (mer moving rows param right) ≤ dist
    (PhysicalChamberOrbitChords.placed rot ax (mer moving rows param left))
    (PhysicalChamberOrbitChords.placed spin bx (mer moving rows param right)) at bound
  rw [placed,dist_self] at bound
  have eqn := FoldedSpliceChamberFibres.packed_injective positive buffer lv rv (dist_le_zero.mp bound)
  have recover (site : Site × ℝ) : (((coords site).1 / √(1-(coords site).1^2),(coords site).2.1),(coords site).2.2) = site := by
    simp only [coords,AxialFaceSignedTube.signed_read_radius]
  rw [← recover left, ← recover right, eqn]

theorem extended_height {base : Set (Sphere (dim+5))} {height : Field ℝ}
    (positive : 0 < param) (tube : BufferedTube moving param) (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows))
    (present : FoldedShortAngularCover.Presentation dim (roundSection moving rows) base height)
    (eqParam : param = parameter dim) : ∃ extended : Site → ℝ, Continuous extended ∧
      (∀ logq label, label ∈ labels → extended (Real.exp logq,label) = height logq label) ∧
      ∀ rad ≥ (0:ℝ), ∀ label ∈ labels, |extended (rad,label)| ≤ 1 / 2 ^ 23 := by
  subst param
  obtain ⟨field,lip,_,reads⟩ := FoldedRadiusHeightGluing.glue_boxes (height := height) (by
    intro top
    obtain ⟨bound,nonneg,control⟩ := FoldedBoundedRadiusHeight.partial_bounds_on_box positive tube rows cap buffer present.jet top
    exact FoldedHeightWallExtension.exists_box_extension nonneg present.continuousHeight present.smoothHeight present.odd control)
  refine ⟨field,lip.continuous,fun logq label hl => by simpa using reads _ (Real.exp_pos logq) label hl,?_⟩
  intro rad hr label hl
  have closed := isClosed_le ((lip.continuous.comp (continuous_id.prodMk (continuous_const (y := label)))).abs) (continuous_const (y := (1/2^23 : ℝ)))
  apply closure_minimal (s := Ioi (0:ℝ)) _ closed (by rwa [closure_Ioi])
  intro value pos
  change |field (value,label)| ≤ _
  rw [reads _ pos label hl]
  exact present.jet.1 _ label hl

end Cartan.FoldedOuterCompactRay

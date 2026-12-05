import Cartan.Lib.FoldedSharpParallelRayLaws
import Cartan.Lib.FoldedLevelRayMotions
import Cartan.Lib.FoldedInteriorAngularChart
import Cartan.Lib.AngularCylinderGradientCalculus

noncomputable section

namespace Cartan.PresentedRegularRayBounds

open Set Filter Topology AngularCylinder FoldedSharpLevelCoordinates
open scoped ContDiff

theorem gradient_length_continuousAt {size : ℕ} {field : Point size → ℝ} {point : Point size}
    (reg : ContDiffAt ℝ 1 field point) : ContinuousAt (fun pos => length (grad field pos)) point := by
  have time := (reg.fderiv_right (m := 0) (by decide)).clm_apply
    (contDiffAt_const (c := ((1, 0) : Point size)))
  have spatial : ContDiffAt ℝ 0 (fun pos : Point size => fderiv ℝ (fun vec => field (pos.1, vec)) pos.2) point := by
    apply ContDiffAt.fderiv (g := Prod.snd) (n := 1) _ contDiffAt_snd (by decide)
    exact reg.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have angular : ContDiffAt ℝ 0 (fun pos : Point size => gradient (fun vec => field (pos.1, vec)) pos.2) point :=
    (InnerProductSpace.toDual ℝ (Vector size)).symm.contDiff.contDiffAt.comp _ spatial
  have projected : ContinuousAt (grad field) point :=
    (time.prodMk (angular.sub ((contDiffAt_snd.inner ℝ angular).smul contDiffAt_snd))).continuousAt
  exact ((projected.fst.mul projected.fst).add (projected.snd.inner projected.snd)).sqrt

def regularLabels : Set ℝ := {label | |label| ∈ Ioo (0 : ℝ) (Real.pi / 6)}

theorem labels_in_closure : SharpContinuation.labels ⊆ closure regularLabels := by
  have inside : Ioo (0 : ℝ) (Real.pi / 6) ∪ Ioo (-(Real.pi / 6)) 0 ⊆ regularLabels := by
    rintro label (pos | neg)
    · change |label| ∈ Ioo (0 : ℝ) (Real.pi / 6)
      rwa [abs_of_pos pos.1]
    · exact ⟨abs_pos.mpr neg.2.ne, by rw [abs_of_neg neg.2]; linarith [neg.1]⟩
  apply Subset.trans _ (closure_mono inside)
  rw [closure_union, closure_Ioo (by positivity : 0 < Real.pi / 6).ne,
    closure_Ioo (by linarith [Real.pi_pos] : -(Real.pi / 6) ≠ (0 : ℝ))]
  intro label valid
  rcases le_total 0 label with pos | neg
  · exact Or.inl ⟨pos, valid.2⟩
  · exact Or.inr ⟨valid.1, neg⟩

theorem extend {param bound : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    (pres : Presentation param sectionMap height graph) {field : Point 6 → ℝ} (cont : ContinuousOn field graph.tube)
    (along : ∀ rotation logq amplitude, |amplitude| < 1 / 2 ^ 22 → ∀ label, label ∈ SharpContinuation.labels →
      ContinuousAt (fun angle => orbitRay sectionMap rotation logq angle amplitude) label)
    (regular : ∀ logq label, label ∈ regularLabels → ∀ amplitude : ℝ, |amplitude| < 1 / 2 ^ 22 →
      ∀ rotation time, |time| = stripTime param (Real.exp logq) →
        field (time, orbitRay sectionMap rotation logq label amplitude) ≤ bound) :
    ∀ point ∈ graph.tube, ‖point.2‖ = 1 → field point ≤ bound := by
  have nonzero (point : Point 6) (mem : point ∈ graph.tube) (unit : ‖point.2‖ = 1) (clock : point.1 ≠ 0) :
      field point ≤ bound := by
    obtain ⟨logq,label,amp,rot,hl,ha,ht,hp⟩ := pres.covers point mem unit clock
    let path := fun angle => (point.1, orbitRay sectionMap rot logq angle amp)
    have same : path label = point := Prod.ext rfl hp.symm
    have curve : ContinuousAt path label := continuousAt_const.prodMk (along rot logq amp ha label hl)
    have atPoint := cont.continuousAt (graph.tube_open.mem_nhds mem)
    rw [← same]
    apply ContinuousWithinAt.closure_le (f := field ∘ path) (labels_in_closure hl)
      (((same.symm ▸ atPoint).comp curve).continuousWithinAt) continuousWithinAt_const
    exact fun angle h => regular _ _ h _ ha _ _ ht
  rintro ⟨time,vec⟩ mem unit
  let path := fun clock : ℝ => (clock, vec)
  have curve : ContinuousAt path time := continuousAt_id.prodMk continuousAt_const
  have stay := curve.eventually_mem (graph.tube_open.mem_nhds mem)
  have contAt := (cont.continuousAt (graph.tube_open.mem_nhds mem)).comp (f := path) curve
  have dense : time ∈ closure ({0}ᶜ : Set ℝ) := dense_compl_singleton (0 : ℝ) time
  have := mem_closure_iff_nhdsWithin_neBot.mp dense
  apply le_of_tendsto (contAt.continuousWithinAt (s := ({0}ᶜ : Set ℝ))).tendsto
  filter_upwards [self_mem_nhdsWithin, stay.filter_mono nhdsWithin_le_nhds] with clock hn hm
  exact nonzero (path clock) hm unit hn

theorem orbit_continuousAt {sectionMap : Field (Vec 4)} (buffer : FoldedCenterPreparation.SectionBuffer sectionMap)
    (rotation : FoldedLevelRayMotions.Rotation) (logq amplitude : ℝ) (small : |amplitude| < 1 / 2 ^ 22)
    (label : ℝ) (valid : label ∈ SharpContinuation.labels) :
    ContinuousAt (fun angle => orbitRay sectionMap rotation logq angle amplitude) label := by
  let path := fun angle => parallelSlice (Folded.sectionSlice sectionMap) logq angle amplitude
  obtain ⟨lower, positive, stretch⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have nonzero : deriv path label ≠ 0 := norm_pos_iff.mp (positive.trans_le
    (stretch logq label amplitude valid (small.le.trans (by norm_num))).1)
  have placed : Continuous (fun vec : Vec 3 => FoldedLevelRayMotions.rotate rotation (FoldedLevelRayMotions.insert vec)) :=
    (FoldedLevelRayMotions.rotate rotation).continuous.comp FoldedLevelRayMotions.insert.continuous
  simpa only [FoldedLevelRayMotions.orbit_as_rotate, Function.comp_apply, Function.comp_def, path] using
    placed.continuousAt.comp (f := path) (differentiableAt_of_deriv_ne_zero nonzero).continuousAt

end Cartan.PresentedRegularRayBounds

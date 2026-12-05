import Cartan.Lib.FoldedAxialRegularSupport
import Cartan.Spec.folded_axial_support_trace_test

noncomputable section

namespace Cartan.FoldedAxialFaceReduction

open Folded SharpContinuation FoldedAxialBarrierContact

def FaceTest (dim : ℕ) (sectionMap : Field (Vec 4)) (height : Field ℝ) : Prop :=
  let trace := contactTrace (sectionSlice sectionMap) (parameter dim)
  ∀ value, ExtendsHeight height value → ∀ (amp : ℝ) (site : ℝ × ℝ), 0 < |amp| → |amp| ≤ 1 / 2 ^ 20 →
    Supports value amp site → (site.1 = 0 ∨ site.2 = Real.pi / 6) → ∀ slack : ℝ, 0 < slack →
    ∃ logq label, regular logq label ∧ dist (Real.exp logq,label) site < slack ∧
      amp * (trace height logq label - trace (trial amp) logq label) < slack

theorem of_faces (faces : ∀ (moving : MovingData) (dim : ℕ), 8 ≤ dim → BufferedTube moving (parameter dim) →
    CylinderBounds moving (parameter dim) → FineCenters moving dim (fun rows force =>
      let sectionMap := roundSection moving rows
      OnClosedGate dim sectionMap force (FaceTest dim sectionMap))) : Spec.folded_axial_support_trace_test := by
  intro moving dim lower param tube cylinder
  obtain ⟨cutoff, positive, both⟩ := (faces moving dim lower tube cylinder).and
    (FoldedAxialRegularSupport.regular_witness lower tube)
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready sectionMap trace time timeIn surface height solution closed value extension amp site
    nonzero small support slack slackPos
  obtain ⟨boundary, interior⟩ := both rows force ready
  by_cases face : site.1 = 0 ∨ site.2 = Real.pi / 6
  · exact boundary time timeIn surface height solution closed value extension amp site nonzero small support face slack slackPos
  · exact interior time timeIn surface height solution closed value extension amp site (abs_pos.mp nonzero) support
      (lt_of_le_of_ne support.1.1 (fun eqn => face (Or.inl eqn.symm)))
      (lt_of_le_of_ne support.2.1.2 (fun eqn => face (Or.inr eqn))) slack slackPos

end Cartan.FoldedAxialFaceReduction

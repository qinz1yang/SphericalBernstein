import Cartan.Lib.FoldedSharpStripEstimates
import Cartan.Lib.FoldedBindingDisk

noncomputable section

namespace Cartan.FoldedCoreSlab

open AngularCylinder Set

def timeAt (param logq : ℝ) : ℝ := stripTime param (Real.exp logq)

def ray (param : ℝ) (sectionMap : Field (Vec 4)) (logq label offset : ℝ)
    (rotation : FoldedBindingDisk.Rotation) : Point 6 :=
  let sample := parallelSlice (Folded.sectionSlice sectionMap) logq label offset
  let matrix := FoldedBindingDisk.rotatedMatrix rotation (sample 0) (sample 1)
  (timeAt param logq, WithLp.toLp 2 (Fin.snoc matrix.ofLp (sample 2)))

def bufferCarrier (param : ℝ) (graph : LevelGraph 6) : Set (Point 6) :=
  {point ∈ graph.carrier | point.1 ∈ timeStrip param (1 / 3) 12}

structure Presents (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (graph : LevelGraph 6) : Prop where
  rays : ∀ logq, Real.exp logq ∈ Ioo (1 / 4) 13 → ∀ label ∈ SharpContinuation.labels,
    ∀ offset : ℝ, |offset| < 1 / 2 ^ 22 → ∀ rotation,
      let point := ray param sectionMap logq label offset rotation
      point ∈ graph.tube ∧ ‖point.2‖ = 1 ∧ graph.distance point = offset ∧
        graph.defining point = offset - height logq label
  covers : ∀ point ∈ bufferCarrier param graph,
    ∃ logq, Real.exp logq ∈ Icc (1 / 3) 12 ∧ ∃ label ∈ SharpContinuation.labels,
      ∃ rotation, point = ray param sectionMap logq label (height logq label) rotation
  closed : IsClosed (bufferCarrier param graph)

theorem Presents.atHeight {param : ℝ} {sectionMap height graph} (model : Presents param sectionMap height graph)
    {logq label : ℝ} (radial : Real.exp logq ∈ Icc (1 / 3) 12) (valid : label ∈ SharpContinuation.labels)
    (bound : |height logq label| ≤ 1 / 2 ^ 23) (rotation : FoldedBindingDisk.Rotation) :
    let point := ray param sectionMap logq label (height logq label) rotation
    point ∈ graph.carrier ∧ graph.distance point = height logq label := by
  obtain ⟨member, unit, distance, defining⟩ := model.rays logq
    ⟨lt_of_lt_of_le (by norm_num) radial.1, lt_of_le_of_lt radial.2 (by norm_num)⟩
    label valid _ (bound.trans_lt (by norm_num)) rotation
  exact ⟨⟨member, unit, defining.trans (sub_self _)⟩, distance⟩

end Cartan.FoldedCoreSlab

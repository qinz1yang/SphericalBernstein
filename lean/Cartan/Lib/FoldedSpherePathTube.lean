import Cartan.Lib.FoldedGateImages
import Cartan.Lib.NormalTubeAmbient
import Cartan.Lib.RoundEmbeddedSurface
import Cartan.Lib.RoundPatchNormalLine

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold

namespace Cartan.FoldedSpherePathTube

open Round FoldedGateImages SharpContinuation

abbrev SphereDiffeo (dim : ℕ) := Diffeomorph (𝓡 (dim + 5)) (𝓡 (dim + 5))
  (Sphere (dim + 5)) (Sphere (dim + 5)) ∞

theorem local_projection {dim : ℕ} {gate : Set (unitInterval × Surface dim)}
    (upgrade : SmoothUpgrade dim gate)
    (realized : ∀ point : gate, ∃ map : SphereMap dim, Embedding (dim := dim + 4) map ∧
      range map = (point.val.2 : Set _)) (path : ContinuousMap unitInterval gate) (center : unitInterval) :
    ∃ (region : Set (Sphere (dim + 5))) (foot : Sphere (dim + 5) → Vec (dim + 6)),
      ContinuousOn foot region ∧ ∀ᶠ time in 𝓝 center, ∃ move : SphereDiffeo dim,
        move '' ((path center).val.2 : Set _) = ((path time).val.2 : Set _) ∧
        ∀ point ∈ ((path center).val.2 : Set _), move point ∈ region ∧ foot (move point) = point.val := by
  classical
  let : Nonempty (Sphere (dim + 4)) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  let surface := ((path center).val.2 : Set (Sphere (dim + 5)))
  obtain ⟨base, embedded, imageEq⟩ := realized (path center)
  have closed : ClosedSurface (dim + 4) surface := by
    rw [show surface = range base from imageEq.symm]
    exact RoundVar.closedSurface_of_embedding (dim + 4) (Sphere (dim + 4)) base embedded
  obtain ⟨_, normal, _, _, unit, _⟩ := upgrade (fun _ => path center) (path center) tendsto_const_nhds
  obtain ⟨radius, tube⟩ := NormalTube.exists_tubeData closed unit
  obtain ⟨_, foot, _, smoothFoot, _, identifies⟩ := tube.tubeCoordinates tube.pos le_rfl
  refine ⟨tubeRegion surface normal radius, foot, smoothFoot.continuousOn, ?_⟩
  by_contra failure
  obtain ⟨times, converge, bad⟩ := exists_seq_forall_of_frequently (not_eventually.mp failure)
  obtain ⟨subseq, other, offset, _, otherUnit, smooth, graphs, small⟩ :=
    upgrade (fun index => path (times index)) (path center) (path.continuous.continuousAt.tendsto.comp converge)
  obtain ⟨_, otherTube⟩ := NormalTube.exists_tubeData closed otherUnit
  obtain ⟨width, positive, _, ambient⟩ := otherTube.ambientGraph
  obtain ⟨index, graphEq, bounds⟩ := (graphs.and (small 0 (min width radius) (lt_min positive tube.pos))).exists
  have heightBound (point) (member : point ∈ inSpace surface) : |offset index point| < min width radius := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using bounds point member
  obtain ⟨move, onBase, imageBase⟩ := ambient (offset index)
    (fun point patch atPatch => (smooth index).contDiffAt.comp patch.base atPatch.smoothAt)
    (fun point member => (heightBound point member).trans_le (min_le_left ..))
  apply bad (subseq index)
  refine ⟨move, imageBase.trans graphEq.symm, ?_⟩
  intro point member
  have ambientMember : point.val ∈ inSpace surface := ⟨point, member, rfl⟩
  have bound := (heightBound point.val ambientMember).trans_le (min_le_right ..)
  obtain ⟨patch, atPatch⟩ := closed.2.2 point.val ambientMember
  have alternatives := RoundPatchNormalLine.unit_unique (fun vec hv => tube.sphere vec hv) atPatch
    (unit.2 _ _ atPatch) (otherUnit.2 _ _ atPatch)
  have ray : ∃ angle : ℝ, |angle| < radius ∧ (move point).val = normalPoint point.val (normal point.val) angle := by
    rcases alternatives with same | opposite
    · exact ⟨_, bound, same ▸ onBase point member⟩
    · refine ⟨-(offset index point.val), by rwa [abs_neg], ?_⟩
      rw [onBase point member, opposite]
      simp [normalPoint]
  obtain ⟨angle, short, equation⟩ := ray
  exact ⟨⟨point.val, ambientMember, angle, short, equation⟩, (identifies _ ambientMember angle short _ equation).1⟩

end Cartan.FoldedSpherePathTube

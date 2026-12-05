import Cartan.Lib.FoldedChamberChordCoordinates
import Cartan.Spec.meridian_orbit_lift_chord_control

noncomputable section

open Set Filter Metric Topology
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedFullOrbitChords

open PhysicalChamberOrbitChords FoldedOrbitChordTransfer FoldedChamberChordCoordinates
  FoldedLiftChords FoldedOrbitLift

theorem graph_coordinates {dim : ℕ} {physical : Field (Vec 4)} {lift : Sphere (dim + 4) → Sphere (dim + 5)}
    (graph : IsMeridianLift physical lift) (point : Sphere (dim + 4)) :
    ∃ site ∈ box, ∃ axis : Vec dim, ‖axis‖ = 1 ∧ ∃ rotation : Rotation,
      point.val = source rotation axis (reference site) ∧
      (lift point).val = placed rotation axis (physical site.1 site.2) := by
  obtain ⟨beta, betaRange, label, labelRange, axis, unit, rotation, first, second, target⟩ :=
    (graph point (lift point)).mp rfl
  refine ⟨(beta, label), ⟨betaRange, labelRange⟩, axis, unit, rotation, ?_, target⟩
  apply (split dim 5).injective
  rw [source, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext first
  apply frame.injective
  change matrixPart point = frame (frame.symm (block rotation (reference (beta,label))))
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact second

theorem positive_matrix_angle {dim : ℕ} {point : Sphere (dim+4)} (nonzero : matrixPart point ≠ 0)
    {site : ℝ × ℝ} (member : site ∈ box) {rotation : Rotation} {axis : Vec dim}
    (sourceEq : point.val = source rotation axis (reference site)) : site ∈ chamber := by
  refine ⟨⟨lt_of_le_of_ne member.1.1 ?_, member.1.2⟩, member.2⟩
  intro zero
  apply nonzero
  unfold matrixPart
  rw [sourceEq, source, LinearIsometryEquiv.apply_symm_apply]
  change frame (frame.symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Subtype.ext
  have zeroVector : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by funext index; fin_cases index <;> rfl
  simp [matrix_eq, FoldedSpectralChord.orbit, reference, ← zero, Polar.eigenvalues, zeroVector]

theorem meridian_chords_lift : Cartan.Spec.meridian_orbit_lift_chord_control := by
  intro dim physical meridians scales lift graph point nonzero
  obtain ⟨site, member, axis, unit, rotation, sourceEq, targetEq⟩ := graph_coordinates graph point
  have inside := positive_matrix_angle nonzero member sourceEq
  obtain ⟨firstSorted, positive, orbitBound, orbitPos, axial, gaps⟩ := scale_data inside (scales site inside)
  obtain ⟨meridianBound, meridianPos, radius, radiusPos, compare⟩ := meridians site inside
  obtain ⟨lip, window, near, lipschitz⟩ := (reference_smooth.contDiffAt (x := site)).hasStrictFDerivAt (by simp) |>.exists_lipschitzOnWith
  obtain ⟨room, roomPos, roomSub⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨small, smallPos, closeCoordinates⟩ := parameter_neighborhood inside (lt_min radiusPos roomPos)
  refine ⟨2 * orbitBound + (lip : ℝ) * meridianBound, by positivity, small, smallPos, ?_⟩
  intro other _ close
  obtain ⟨next, otherMember, otherAxis, otherUnit, otherRotation, otherSource, otherTarget⟩ := graph_coordinates graph other
  have sourceDist : dist (source otherRotation otherAxis (reference next)) (source rotation axis (reference site)) = dist other point := by
    rw [← sourceEq, ← otherSource]; rfl
  have refClose := reference_chord_le otherRotation rotation otherUnit unit otherMember member
  rw [sourceDist] at refClose
  obtain ⟨otherInside, closeSite⟩ := closeCoordinates next otherMember (refClose.trans_lt close)
  obtain ⟨otherSorted, otherPositive, _⟩ := scale_data otherInside (scales next otherInside)
  have meridian := compare next otherInside (lt_of_lt_of_le closeSite (min_le_left ..))
  change dist next site ≤ meridianBound * dist (physical next.1 next.2) (physical site.1 site.2) at meridian
  have refMeridian := lipschitz.dist_le_mul site (mem_of_mem_nhds near) next (roomSub (lt_of_lt_of_le closeSite (min_le_right ..)))
  have combined : dist (reference site) (reference next) ≤ ((lip : ℝ) * meridianBound) * dist (physical site.1 site.2) (physical next.1 next.2) := by
    rw [mul_assoc]
    apply refMeridian.trans (mul_le_mul_of_nonneg_left _ lip.coe_nonneg)
    rwa [dist_comm site next, dist_comm (physical site.1 site.2) (physical next.1 next.2)]
  have upper := transfer rotation otherRotation unit otherUnit site next orbitPos.le (mul_nonneg lip.coe_nonneg meridianPos.le)
    axial gaps firstSorted otherSorted positive otherPositive combined
  rw [← sourceEq, ← otherSource, ← targetEq, ← otherTarget] at upper
  simpa only [Subtype.dist_eq, dist_comm other.val point.val, dist_comm (lift other).val (lift point).val] using upper

end Cartan.FoldedFullOrbitChords

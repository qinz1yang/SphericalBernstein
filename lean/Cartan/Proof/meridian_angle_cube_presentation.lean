import Cartan.Spec.meridian_angle_cube_presentation
import Cartan.Lib.FoldedChamberChordCoordinates
import Cartan.Lib.FoldedGraphTargets

noncomputable section

open Set Metric
open scoped Matrix.Norms.Frobenius

namespace Cartan.Proof

open MeridianAngularCube FoldedEndpointOrbits FoldedGraphDiagonal FoldedGapSpectralRecovery

private theorem joined_closed_cube {frontDim backDim : ℕ} {front : Vec frontDim} {back : Vec backDim}
    (frontMem : front ∈ closedCube frontDim) (backMem : back ∈ closedCube backDim) :
    Round.join front back ∈ closedCube (frontDim + backDim) := by
  apply (Fin.forall_fin_add (fun index => Round.join front back index ∈ Icc (0 : ℝ) 1)).2
  exact ⟨fun index => by simpa [Round.join] using frontMem index,
    fun index => by simpa [Round.join] using backMem index⟩

private theorem split_open_cube {frontDim backDim : ℕ} {angles : Vec (frontDim + backDim)}
    (member : angles ∈ openCube (frontDim + backDim)) :
    (split frontDim backDim angles).fst ∈ openCube frontDim ∧
    (split frontDim backDim angles).snd ∈ openCube backDim :=
  ⟨fun index => member (Fin.castAdd backDim index), fun index => member (Fin.natAdd frontDim index)⟩

private theorem flag_eq_at_sample (point : Vec 4) (positive : ∀ index, 0 < gap point.ofLp index)
    (left right : Rotation) : flagPoint left = flagPoint right ↔
    conjugate left (diagonalPart point) = conjugate right (diagonalPart point) := by
  let reference : Vec 4 := !₂[1, 0, 0, 0]
  have referenceGap (index : Fin 3) : planeGap reference index ≠ 0 := by
    rw [FoldedChamberChordCoordinates.planeGap_eq]
    fin_cases index <;> norm_num [reference, gap]
  have pointGap (index : Fin 3) : planeGap point index ≠ 0 := by
    rw [FoldedChamberChordCoordinates.planeGap_eq]
    exact (positive index).ne'
  exact ⟨fun equal => conjugate_source_eq (source := point) (target := reference)
      (fun index vanished => (referenceGap index vanished).elim) equal,
    fun equal => conjugate_source_eq (source := reference) (target := point)
      (fun index vanished => (pointGap index vanished).elim) equal⟩

private theorem sample_injective_on_cube {dim : ℕ} (axis : AxisChart dim) (flag : FlagChart)
    (point : Vec 4) (axial : 0 < point 2) (positive : ∀ index, 0 < gap point.ofLp index) :
    InjOn (sample axis flag point) (openCube (dim + 3)) := by
  intro first firstMem second secondMem equal
  let parts := split dim 3
  change PhysicalChamberOrbitChords.placed (flag.rotation (parts first).snd)
    (axis.axis (parts first).fst) point = PhysicalChamberOrbitChords.placed
    (flag.rotation (parts second).snd) (axis.axis (parts second).fst) point at equal
  rw [PhysicalChamberOrbitChords.placed_blocks, PhysicalChamberOrbitChords.placed_blocks] at equal
  have blocks := (coordinates (dim + 1)).symm.injective equal
  have axes := congrArg (fun value : Blocks (dim + 1) => value.fst) blocks
  have matrices := congrArg (fun value : Blocks (dim + 1) => value.snd.fst) blocks
  have firstOpen := split_open_cube firstMem
  have secondOpen := split_open_cube secondMem
  apply parts.injective
  apply WithLp.ofLp_injective 2
  exact Prod.ext (axis.injOn firstOpen.1 secondOpen.1 (smul_right_injective _ axial.ne' axes))
    (flag.injOn firstOpen.2 secondOpen.2 ((flag_eq_at_sample point positive _ _).2 matrices))

private theorem chart_orbit_witness {dim : ℕ} (axis : AxisChart dim) (flag : FlagChart)
    (sectionMap : Field (Vec 4)) (regular : RegularMeridian sectionMap) (param : Vec (dim + 5))
    (siteMem : site dim param ∈ PhysicalChamberForms.chamber) :
    ∃ point ∈ Folded.meridianOrbit (dim + 1) (sectionMap (site dim param).1 (site dim param).2),
      point.val = chart axis flag sectionMap param := by
  let parts := split dim 3 (angular dim param)
  have unit : ‖chart axis flag sectionMap param‖ = 1 :=
    (FoldedGraphTargets.target_norm (flag.rotation parts.snd) (axis.axis parts.fst) (axis.unit _) _).trans
      (regular _ _ siteMem).2.1
  exact ⟨⟨_, mem_sphere_zero_iff_norm.mpr unit⟩, ⟨axis.axis parts.fst, axis.unit _, flag.rotation parts.snd, rfl⟩, rfl⟩

private theorem param_eq_of_angles_site {dim : ℕ} {first second : Vec (dim + 5)}
    (angles : angular dim first = angular dim second) (sites : site dim first = site dim second) :
    first = second := by
  apply (split (dim + 3) 2).injective
  apply WithLp.ofLp_injective 2
  apply Prod.ext angles
  apply PiLp.ext
  intro index
  fin_cases index
  · exact congrArg Prod.fst sites
  · exact congrArg Prod.snd sites

theorem meridian_angle_cube_presentation : Cartan.Spec.meridian_angle_cube_presentation := by
  intro dim axis flag sectionMap regular
  constructor
  · apply Subset.antisymm
    · rintro _ ⟨point, ⟨beta, label, siteMem, direction, unit, rotation, orbitEq⟩, rfl⟩
      obtain ⟨axisCoord, axisMem, axisEq⟩ := axis.covers direction unit
      obtain ⟨flagCoord, flagMem, flagEq⟩ := flag.covers rotation
      let angles := Round.join axisCoord flagCoord
      let param := Round.join angles !₂[beta, label]
      have paramAngles : angular dim param = angles := by simp [angular, param, Polar.split_join_vectors]
      have paramSite : site dim param = (beta, label) := by simp [site, param, Polar.split_join_vectors]
      refine ⟨param, ⟨?_, ?_⟩, ?_⟩
      · rw [paramAngles]
        exact joined_closed_cube axisMem flagMem
      · rw [paramSite]
        exact siteMem
      · simp only [chart, paramSite, paramAngles, sample, angles, Polar.split_join_vectors]
        apply Eq.trans _ orbitEq.symm
        apply FoldedGraphTargets.target_equal
        · exact congrArg ((sectionMap beta label 2) • ·) axisEq
        · exact (flag_eq_at_sample _ (regular beta label siteMem).2.2.2.2 _ _).1 flagEq
    · rintro _ ⟨param, ⟨_, siteMem⟩, rfl⟩
      obtain ⟨point, orbitMem, value⟩ := chart_orbit_witness axis flag sectionMap regular param siteMem
      exact ⟨point, ⟨_, _, siteMem, orbitMem⟩, value⟩
  · intro disjoint first firstMem second secondMem equal
    obtain ⟨left, leftMem, leftEq⟩ := chart_orbit_witness axis flag sectionMap regular first firstMem.2
    obtain ⟨right, rightMem, rightEq⟩ := chart_orbit_witness axis flag sectionMap regular second secondMem.2
    have samePoint : left = right := Subtype.ext (leftEq.trans (equal.trans rightEq.symm))
    have sameSite : site dim first = site dim second :=
      Set.pairwiseDisjoint_iff.mp disjoint firstMem.2 secondMem.2 ⟨left, leftMem, samePoint.symm ▸ rightMem⟩
    have info := regular _ _ secondMem.2
    apply param_eq_of_angles_site _ sameSite
    apply sample_injective_on_cube axis flag _ info.2.2.2.1 info.2.2.2.2 firstMem.1 secondMem.1
    simpa only [chart, sameSite] using equal

end Cartan.Proof

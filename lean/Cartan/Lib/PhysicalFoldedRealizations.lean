import Cartan.Lib.PhysicalFoldedBlockTests
import Cartan.Lib.PhysicalFoldedSectionJets
import Cartan.Lib.FoldedMatrixAmbientBlocks

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace Cartan.PhysicalFoldedRealizations

open FoldedBindingMatrix FoldedBindingAmbient PhysicalFoldedBlockTests PhysicalFoldedCoefficients PhysicalFoldedSectionJets
open FoldedBindingFrame (parameters)

variable {dim : ℕ} {center : PhysicalCenter}

def rawPosition (dim : ℕ) (center : PhysicalCenter) := ambient dim (ray center)

def rawNormal (dim : ℕ) (center : PhysicalCenter) := ambient dim (normal center)

theorem valid_sample (bounds : baseBounds dim center) (beta : ℝ) : Valid center (Real.sin beta^2) :=
  valid_of_bounds bounds ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

theorem parameter_smooth (bounds : baseBounds dim center) (beta label : ℝ) :
    ContDiffAt ℝ ∞ (ray center) (parameters beta label) ∧ ContDiffAt ℝ ∞ (normal center) (parameters beta label) := by
  refine smooth_pair _ _ (valid_sample bounds beta) ?_
  change 0 ≤ (Real.sin beta^2)^3 - (Real.sin beta^3 * Real.sin (3*label))^2
  rw [show (Real.sin beta^2)^3 - (Real.sin beta^3 * Real.sin (3*label))^2 =
    (Real.sin beta)^6 * (1 - Real.sin (3*label)^2) by ring]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sin_sq_le_one _))

theorem sample_invariants (rotation : Rotation) (axis : Vec dim) (beta label : ℝ) :
    invariants (sourceCoords dim (PhysicalSignedTube.sourceSample rotation axis beta label)).2 = parameters beta label := by
  rw [source_blocks]
  exact invariants_plane ..

theorem raw_smooth (bounds : baseBounds dim center) (rotation : Rotation) (axis : Vec dim) (beta label : ℝ) :
    let pos := PhysicalSignedTube.sourceSample rotation axis beta label
    ContDiffAt ℝ ∞ (rawPosition dim center) pos ∧ ContDiffAt ℝ ∞ (rawNormal dim center) pos := by
  have hs := parameter_smooth bounds beta label
  rw [← sample_invariants rotation axis] at hs
  exact ⟨ambient_smooth hs.1, ambient_smooth hs.2⟩

theorem raw_position_sample (center : PhysicalCenter) (rotation : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) (beta label : ℝ) :
    rawPosition dim center (PhysicalSignedTube.sourceSample rotation axis beta label) = placed rotation axis (sectionRay center beta label) := by
  rw [rawPosition, ambient_sample _ rotation axis unit, ray_eq]
  rfl

theorem raw_normal_sample (bounds : baseBounds dim center) (rotation : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) (beta label : ℝ) :
    rawNormal dim center (PhysicalSignedTube.sourceSample rotation axis beta label) = placed rotation axis (sectionNormal center beta label) := by
  rw [rawNormal, ambient_sample _ rotation axis unit, normal_eq _ _ _ (valid_sample bounds _)]
  rfl

theorem raw_properties (bounds : baseBounds dim center) (rotation : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) (beta label : ℝ) :
    let pos := PhysicalSignedTube.sourceSample rotation axis beta label
    rawPosition dim center pos ≠ 0 ∧ rawNormal dim center pos ≠ 0 ∧ ⟪rawNormal dim center pos, rawPosition dim center pos⟫_ℝ = 0 := by
  dsimp only
  rw [raw_position_sample center rotation axis unit, raw_normal_sample bounds rotation axis unit, placed_inner _ _ unit, section_inner]
  have len (sample : Vec 4) : ‖placed rotation axis sample‖ = ‖sample‖ := FoldedMatrixAmbientBlocks.norm_act_meridian _ _ unit _
  have block := (bounds.2.2.1 _ ⟨sq_nonneg _, Real.sin_sq_le_one beta⟩ _ ⟨sq_nonneg _, Real.sin_sq_le_one (3*label)⟩).2.2
  refine ⟨?_, ?_, rfl⟩
  · intro eq
    have hz := len (sectionRay center beta label)
    rw [eq, norm_zero] at hz
    have hs := ray_square center beta label
    rw [← hz] at hs
    nlinarith [sq_nonneg (Real.sin beta ^ 3 * Real.sin (3*label) * heightAt center (Real.sin beta^2))]
  · intro eq
    have hz := len (sectionNormal center beta label)
    rw [eq, norm_zero] at hz
    rw [← normal_square center beta label, ← hz] at block
    norm_num at block

theorem realized_pair (bounds : baseBounds dim center) (rotation : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) (beta label : ℝ) :
    let pos := PhysicalSignedTube.sourceSample rotation axis beta label
    direction (rawPosition dim center pos) = placed rotation axis (physicalFrame center beta label).1 ∧
    direction (rawNormal dim center pos) = placed rotation axis (physicalFrame center beta label).2 := by
  dsimp only
  rw [raw_position_sample _ _ _ unit, raw_normal_sample bounds _ _ unit, frame_pair]
  exact ⟨(FoldedMatrixAmbientBlocks.act_meridian_direction _ _ unit _).symm,
    (FoldedMatrixAmbientBlocks.act_meridian_direction _ _ unit _).symm⟩

end Cartan.PhysicalFoldedRealizations

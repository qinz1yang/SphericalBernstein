import Cartan.Lib.FoldedBindingAmbient
import Cartan.Lib.FoldedMatrixAmbientBlocks
import Cartan.Proof.cartan_folded_base_source_coverage

noncomputable section

open Set Manifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Cartan.PhysicalFoldedCoefficientLift

open FoldedBindingAmbient FoldedBindingFrame FoldedBindingMatrix PhysicalTubeTransfer

theorem ambient_regular {dim : ℕ} (coeff : ℝ × ℝ → Vec 4) (point : Vec (dim + 5))
    (regular : ContDiffAt ℝ ∞ coeff (invariants ((sourceCoords dim point).2))) :
    ContDiffAt ℝ ∞ (ambient dim coeff) point := by
  let parts := sourceCoords dim point
  have pair := invariants_smooth.comp (contDiff_snd (E := Vec dim))
  have terms : ContDiffAt ℝ ∞ (fun arg : Vec dim × Vec 5 => coeff (invariants arg.2)) parts :=
    regular.comp parts pair.contDiffAt
  have idx := (contDiffAt_piLp 2).mp terms
  have quad := quadratic_smooth.comp (contDiff_snd (E := Vec dim))
  have block : ContDiffAt ℝ ∞ (blockMap coeff) parts :=
    ((idx 2).smul contDiffAt_fst).prodMk
      ((((idx 0).smul contDiffAt_snd).add ((idx 1).smul quad.contDiffAt)).prodMk (idx 3))
  exact (targetCoords dim).symm.contDiff.contDiffAt.comp point
    (block.comp point (sourceCoords dim).contDiff.contDiffAt)

theorem sample_identities {dim : ℕ} (coeff : ℝ × ℝ → Vec 4) (foot : Sphere (dim + 4))
    (rotation : Rotation) (axis : Vec dim) (beta label : ℝ)
    (sample : foot.val = PhysicalSignedTube.sourceSample rotation axis beta label) :
    invariants (sourceCoords dim foot.val).2 = parameters beta label ∧
      ambient dim coeff foot.val = act rotation 1 (Folded.meridianPoint axis
        (meridian beta label (coeff (parameters beta label)))) := by
  have blocks := congrArg (split dim 5) sample
  rw [PhysicalSignedTube.sourceSample, LinearIsometryEquiv.apply_symm_apply] at blocks
  constructor
  · change invariants ((split dim 5) foot.val).snd = _
    rw [blocks]
    exact invariants_plane rotation (Real.sin beta) label
  · apply ambient_on_presentation
    · rw [blocks]; rfl
    · rw [FoldedOrbitLift.matrixPart, blocks]
      exact frame.apply_symm_apply _

theorem realize {dim : ℕ} (positive : 0 < dim) (coeff : ℝ × ℝ → Vec 4)
    (sectionMap : Field (Vec 4))
    (regular : ∀ beta label, ContDiffAt ℝ ∞ coeff (parameters beta label))
    (agrees : ∀ beta label, meridian beta label (coeff (parameters beta label)) = sectionMap beta label)
    (unitLength : ∀ beta label, ‖sectionMap beta label‖ = 1) :
    ∃ base : Parametrization dim, ContMDiff (𝓡 (dim + 4)) (𝓡 (dim + 5)) ∞ base ∧
      Samples sectionMap (fun foot => (base foot).val) := by
  let _ : Fact (Module.finrank ℝ (Vec (dim + 5)) = dim + 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ : Fact (Module.finrank ℝ (Vec (dim + 6)) = dim + 5 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have global (foot : Sphere (dim + 4)) :
      ContDiffAt ℝ ∞ (ambient dim coeff) foot.val ∧ ‖ambient dim coeff foot.val‖ = 1 := by
    obtain ⟨beta, _, label, _, rotation, axis, axisUnit, sample⟩ :=
      Proof.cartan_folded_base_source_coverage dim positive foot
    obtain ⟨params, formula⟩ := sample_identities coeff foot rotation axis beta label sample
    constructor
    · apply ambient_regular
      rw [params]
      exact regular beta label
    · rw [formula, agrees, FoldedMatrixAmbientBlocks.norm_act_meridian rotation axis axisUnit, unitLength]
  have member (foot : Sphere (dim + 4)) := mem_sphere_zero_iff_norm.mpr (global foot).2
  refine ⟨fun foot => ⟨ambient dim coeff foot.val, member foot⟩, ?_, ?_⟩
  · apply ContMDiff.codRestrict_sphere
    intro foot
    exact (global foot).1.contMDiffAt.comp foot
      (contMDiff_coe_sphere (E := Vec (dim + 5)) (n := dim + 4) foot)
  · intro beta _ label _ rotation axis _ foot sample
    exact (sample_identities coeff foot rotation axis beta label sample).2.trans (by rw [agrees])

end Cartan.PhysicalFoldedCoefficientLift

import Cartan.Spec.folded_lift_smooth_matrix_locus
import Cartan.Lib.FoldedMatrixAmbientLift
import Cartan.Lib.RoundSphereFlow

noncomputable section

open Manifold TopologicalSpace
open scoped Manifold ContDiff Matrix.Norms.Frobenius

namespace Cartan.Proof

open FoldedMatrixAmbientBlocks FoldedMatrixAmbientLift

theorem folded_lift_smooth_matrix_locus : Cartan.Spec.folded_lift_smooth_matrix_locus := by
  intro data dim param _ buffer rows hrows lift graph point hmatrix
  letI : Fact (Module.finrank ℝ (Vec (dim + 5)) = dim + 4 + 1) := RoundVar.factFinrankSpace (dim + 4)
  letI : Fact (Module.finrank ℝ (Vec (dim + 6)) = dim + 5 + 1) := RoundVar.factFinrankSpace (dim + 5)
  let region : Opens (Sphere (dim + 4)) := ⟨{source | sourceFive dim source.val ≠ 0},
    isOpen_ne_fun ((sourceFive dim).continuous.comp continuous_subtype_val) continuous_const⟩
  have inside : point ∈ region := by
    intro hz
    apply hmatrix
    change frame (sourceFive dim point.val) = 0
    rw [hz, map_zero]
  have formula := smooth_realization_at data dim param buffer rows hrows lift graph
  have agree : (fun source : region => (lift source.val).val) =
      fun source => direction (dilatedVector data dim param rows source.val.val) :=
    funext fun source => (formula source.val source.property).1.symm
  have smooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) ∞ (fun source : region => (lift source.val).val) := by
    rw [agree]
    intro source
    have ambient := (formula source.val source.property).2.contMDiffAt
    have incl : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 5)) ∞ (fun arg : region => arg.val.val) :=
      (contMDiff_coe_sphere (E := Vec (dim + 5)) (n := dim + 4)).comp contMDiff_subtype_val
    simpa only [Function.comp_def] using ambient.comp source (incl source)
  have sphereSmooth : ContMDiff (𝓡 (dim + 4)) (𝓡 (dim + 5)) ∞ (fun source : region => lift source.val) :=
    smooth.codRestrict_sphere (fun source => (lift source.val).property)
  exact (contMDiffAt_subtype_iff (x := (⟨point, inside⟩ : region))).mp (sphereSmooth _)

end Cartan.Proof

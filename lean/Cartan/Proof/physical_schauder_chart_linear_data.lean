import Cartan.Spec.physical_schauder_chart_linear_data
import Cartan.Lib.SchauderPhysicalFluxDerivatives
import Cartan.Lib.SchauderJetFamilyBounds

noncomputable section

open Set
open scoped InnerProductSpace ContDiff

namespace Cartan.Proof

open PhysicalSchauderAtlas DivergenceJets SchauderCompactJetPullback SchauderJetFamilyBounds

theorem physical_schauder_chart_linear_data : Cartan.Spec.physical_schauder_chart_linear_data := by
  classical
  intro dim center normal tube atlas exponent bound positive power nonnegative
  let radius : ℝ := 1 / 320000
  have data (index : Fin atlas.count) (pair : ℝ × Jet (dim+4))
      (member : pair ∈ Icc (0 : ℝ) 1 ×ˢ jetBox (dim+4) radius bound) :=
    SchauderPhysicalFluxDerivatives.patch_data tube (atlas.patch index) (jet := pair.2)
      (Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 3) member.2.1)
      ((abs_le.mpr member.2.2.1).trans (by norm_num [radius] : radius ≤ 1 / 1024)) pair.1
  choose lower upper cap lowerPos ordered capPos patchBound using fun index =>
    family_bounds (flux := flux (atlas.patch index).chart normal) (source := source (atlas.patch index).chart normal)
      positive power nonnegative (data index)
  by_cases inhabited : (Finset.univ : Finset (Fin atlas.count)).Nonempty
  · obtain ⟨lowIndex, _, minimum⟩ := Finset.univ.exists_min_image lower inhabited
    obtain ⟨highIndex, _, maximum⟩ := Finset.univ.exists_max_image upper inhabited
    obtain ⟨capIndex, _, capMaximum⟩ := Finset.univ.exists_max_image cap inhabited
    refine ⟨lower lowIndex, upper highIndex, cap capIndex, lowerPos _, (ordered _).trans (maximum _ (Finset.mem_univ lowIndex)), capPos _, ?_⟩
    intro index time height heightReg heightGate
    dsimp only
    intro firstControl equation
    let patch := atlas.patch index
    have inside : ball (dim+4) 2 ⊆ ball (dim+4) 3 := Metric.ball_subset_ball (by norm_num)
    have regular : ContDiffOn ℝ 2 (height ∘ patch.chart) (ball (dim+4) 2) :=
      heightReg.comp_contDiffOn ((patch.regular.of_le (by decide : (2 : ℕ∞ω) ≤ 4)).mono inside)
    have strip (point : Vec (dim+4)) (hm : point ∈ ball (dim+4) 2) : |(height ∘ patch.chart) point| ≤ radius := by
      have boundHeight := heightGate _ (SchauderPatchRayCoordinates.chart_mem patch (inside hm))
      dsimp only [Function.comp_apply, radius]
      linarith
    obtain ⟨rhs, pde, heightBound, coeffBound, rhsBound⟩ :=
      patchBound index time (height ∘ patch.chart) regular strip firstControl equation
    have larger := capMaximum index (Finset.mem_univ _)
    refine ⟨rhs, ⟨pde.regular, pde.symmetric, ?_, pde.equation⟩, fun point hm => (heightBound point hm).trans larger,
      increase_bound coeffBound larger, increase_bound rhsBound larger⟩
    intro point hm vec
    obtain ⟨small, big⟩ := pde.elliptic point hm vec
    exact ⟨(mul_le_mul_of_nonneg_right (minimum index (Finset.mem_univ _)) (sq_nonneg _)).trans small,
      big.trans (mul_le_mul_of_nonneg_right (maximum index (Finset.mem_univ _)) (sq_nonneg _))⟩
  · exact ⟨1, 1, 0, one_pos, le_rfl, le_rfl, fun index => (inhabited ⟨index, Finset.mem_univ _⟩).elim⟩

end Cartan.Proof

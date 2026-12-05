import Cartan.Lib.RoundNormalPatchShell

noncomputable section

open Set Filter Cartan.Round
open scoped ContDiff Topology InnerProductSpace Matrix

namespace Cartan.PatchCoordinates

variable {dim amb : ℕ} {surface : Set (Space amb)} {point : Space amb} {patch : Patch dim amb}

theorem chart_smooth (atPatch : patch.At surface point) : ContDiffAt ℝ ∞ patch.chart patch.base := by
  obtain ⟨_, domain, member, opened, smooth, _⟩ := atPatch
  exact smooth.contDiffAt (opened.mem_nhds member)

theorem chart_mem (atPatch : patch.At surface point) : ∀ᶠ coord in 𝓝 patch.base, patch.chart coord ∈ surface := by
  obtain ⟨_, domain, member, opened, _, _, _, region, _, image⟩ := atPatch
  filter_upwards [opened.mem_nhds member] with coord inside
  exact (image ▸ (show patch.chart coord ∈ patch.chart '' domain from ⟨coord, inside, rfl⟩)).1

theorem frame_independent (atPatch : patch.At surface point) :
    LinearIndependent ℝ (first patch.chart patch.base) := by
  obtain ⟨_, domain, member, _, _, injective, _⟩ := atPatch
  change LinearIndependent ℝ (fun idx => (fderiv ℝ patch.chart patch.base) (EuclideanSpace.single idx 1))
  simpa only [first, axis, Function.comp_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe] using (EuclideanSpace.basisFun (Fin dim) ℝ).toBasis.linearIndependent.map'
      (fderiv ℝ patch.chart patch.base).toLinearMap (LinearMap.ker_eq_bot_of_injective (injective _ member))

theorem axis_expansion (vector : Space dim) : ∑ idx, vector idx • axis idx = vector := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis] using
    (EuclideanSpace.basisFun (Fin dim) ℝ).sum_repr vector

def tangentReader (patch : Patch dim amb) : Space amb →L[ℝ] Space dim :=
  ∑ row, (∑ col, (metric patch.chart patch.base)⁻¹ row col • innerSL ℝ (first patch.chart patch.base col)).smulRight
    (axis row)

theorem reader_apply (vector : Space amb) : tangentReader patch vector =
    ∑ row, tangentCoeffs patch.chart patch.base vector row • axis row := by
  simp only [tangentReader, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply, tangentCoeffs, Matrix.mulVec, dotProduct]

theorem reader_perp {vector : Space amb} (perp : ∀ idx, ⟪first patch.chart patch.base idx, vector⟫_ℝ = 0) :
    tangentReader patch vector = 0 := by simp [reader_apply, tangentCoeffs, Matrix.mulVec, dotProduct, perp]

theorem reader_first (atPatch : patch.At surface point) (idx : Fin dim) :
    tangentReader patch (first patch.chart patch.base idx) = axis idx := by
  classical
  let gram := metric patch.chart patch.base
  have unit : IsUnit gram.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (frame_independent atPatch))
  have entry (row) : tangentCoeffs patch.chart patch.base (first patch.chart patch.base idx) row =
      if row = idx then 1 else 0 := by
    exact congrFun (congrFun (Matrix.nonsing_inv_mul gram unit) row) idx
  simp [reader_apply, entry, ite_smul]

theorem reader_leftInverse (atPatch : patch.At surface point) (vector : Space dim) :
    tangentReader patch (fderiv ℝ patch.chart patch.base vector) = vector := by
  conv_lhs => rw [← axis_expansion vector]
  simp only [map_sum, map_smul]
  change ∑ idx, vector idx • tangentReader patch (first patch.chart patch.base idx) = vector
  simpa only [reader_first atPatch] using axis_expansion vector

theorem locally_parametrized (atPatch : patch.At surface point) (nearBase : Set (Space dim))
    (near : nearBase ∈ 𝓝 patch.base) : ∀ᶠ vec in 𝓝 point, vec ∈ surface → vec ∈ patch.chart '' nearBase := by
  obtain ⟨rfl, domain, member, opened, _, _, embedding, region, regionOpen, imageEq⟩ := atPatch
  let base : domain := ⟨patch.base, member⟩
  have small : (Subtype.val ⁻¹' nearBase : Set domain) ∈ 𝓝 base := continuous_subtype_val.continuousAt near
  rw [embedding.nhds_eq_comap] at small
  obtain ⟨nbhd, hn, hsmall⟩ := Filter.mem_comap.mp small
  have inRegion : patch.chart patch.base ∈ region := (imageEq ▸
    (show patch.chart patch.base ∈ patch.chart '' domain from ⟨_, member, rfl⟩)).2
  filter_upwards [hn, regionOpen.mem_nhds inRegion] with vec inNbhd inRegion' inSurf
  obtain ⟨coord, inside, rfl⟩ := imageEq.symm ▸ (show vec ∈ surface ∩ region from ⟨inSurf, inRegion'⟩)
  exact ⟨coord, hsmall (show (⟨coord, inside⟩ : domain) ∈ _ from inNbhd), rfl⟩

theorem smooth_local_coordinates (atPatch : patch.At surface point) :
    ∃ coords : Space amb → Space dim, coords point = patch.base ∧ ContDiffAt ℝ ∞ coords point ∧
      ∀ᶠ vec in 𝓝 point, vec ∈ surface → patch.chart (coords vec) = vec := by
  let read := tangentReader patch
  let project := read ∘ patch.chart
  have smooth := read.contDiff.contDiffAt.comp patch.base (chart_smooth atPatch)
  have diff := read.hasFDerivAt.comp patch.base ((chart_smooth atPatch).differentiableAt (by simp)).hasFDerivAt
  have ident : read.comp (fderiv ℝ patch.chart patch.base) = ContinuousLinearMap.id ℝ (Space dim) := by
    ext1 vec
    exact reader_leftInverse atPatch vec
  rw [ident] at diff
  let equiv := ContinuousLinearEquiv.refl ℝ (Space dim)
  have rule : HasFDerivAt project (equiv : _ →L[ℝ] _) patch.base := diff
  let inv := smooth.localInverse rule (by simp)
  have hbase : inv (project patch.base) = patch.base := smooth.localInverse_apply_image rule (by simp)
  have heq := (smooth.hasStrictFDerivAt' rule (by simp)).eventually_left_inverse
  refine ⟨inv ∘ read, ?_, ?_, ?_⟩
  · rw [← atPatch.1]; exact hbase
  · rw [← atPatch.1]
    have hinv : ContDiffAt ℝ ∞ inv (read (patch.chart patch.base)) := smooth.to_localInverse rule (by simp)
    exact hinv.comp (patch.chart patch.base) read.contDiff.contDiffAt
  · filter_upwards [locally_parametrized atPatch _ heq] with vec localRep inside
    obtain ⟨coord, hc, rfl⟩ := localRep inside
    exact congrArg patch.chart (show inv (project coord) = coord from hc)

end Cartan.PatchCoordinates

import Cartan.Lib.RoundPatchLocalRetraction
import Cartan.Lib.RoundPatchTangentCoordinates
import Cartan.Lib.AngularAreaRegularity

noncomputable section

open Set Filter Topology Submodule
open scoped ContDiff InnerProductSpace

namespace Cartan.RoundPatchNormalLine

open Cartan.Round

def cofactor {size : ℕ} (rows : Fin size → Space (size + 1)) : Space (size + 1) :=
  WithLp.toLp 2 fun index => (-1) ^ index.val *
    Matrix.det (fun row col : Fin size => rows row (index.succAbove col))

private def rowMatrix {size : ℕ} (vec : Space (size + 1)) (rows : Fin size → Space (size + 1)) :
    Matrix (Fin (size + 1)) (Fin (size + 1)) ℝ := fun row => (Fin.cons (α := fun _ => Space (size + 1)) vec rows row).ofLp

theorem inner_cofactor {size : ℕ} (rows : Fin size → Space (size + 1)) (vec : Space (size + 1)) :
    ⟪vec, cofactor rows⟫_ℝ = (rowMatrix vec rows).det := by
  rw [Matrix.det_succ_row_zero, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro index _
  simp [rowMatrix, cofactor, Matrix.submatrix, Real.inner_apply, mul_comm, mul_assoc, mul_left_comm]
  exact Or.inl rfl

theorem cofactor_perp {size : ℕ} (rows : Fin size → Space (size + 1)) (index : Fin size) :
    ⟪rows index, cofactor rows⟫_ℝ = 0 := by
  rw [inner_cofactor]
  apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero index).symm
  simp [rowMatrix]

theorem cofactor_ne_zero {size : ℕ} {rows : Fin size → Space (size + 1)}
    (indep : LinearIndependent ℝ rows) : cofactor rows ≠ 0 := by
  have proper : span ℝ (range rows) ≠ ⊤ := by
    intro full
    have rank := finrank_span_eq_card indep
    rw [full, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at rank
    omega
  obtain ⟨vec, -, outside⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr proper)
  let mat := rowMatrix vec rows
  let equiv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (size+1) => ℝ)
  have independence : LinearIndependent ℝ mat.row := (indep.finCons outside).map' equiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr equiv.injective)
  have nonzero := (mat.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_rows_iff_isUnit.mp independence)).ne_zero
  intro zero
  apply nonzero
  change (rowMatrix vec rows).det = 0
  rw [← inner_cofactor, zero, inner_zero_right]

abbrev rowsAt {dim : ℕ} (chart : Space dim → Space (dim + 2)) (base : Space dim) : Fin (dim + 1) → Space (dim + 2) :=
  Fin.cons (chart base) (first chart base)

def patchNormal {dim : ℕ} (chart : Space dim → Space (dim + 2)) (base : Space dim) : Space (dim + 2) :=
  direction (cofactor (rowsAt chart base))

variable {dim : ℕ} {carrier : Set (Space (dim + 2))} {point : Space (dim + 2)} {patch : Patch dim (dim + 2)}

theorem rows_independent (sphere : ∀ vec ∈ carrier, ‖vec‖ = 1) (atPatch : patch.At carrier point) :
    LinearIndependent ℝ (rowsAt patch.chart patch.base) := by
  apply (PatchCoordinates.frame_independent atPatch).finCons
  have unit := sphere _ (atPatch.locally_mem.self_of_nhds)
  have ortho : span ℝ (range (first patch.chart patch.base)) ≤ (ℝ ∙ patch.chart patch.base)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨index, rfl⟩
    exact mem_orthogonal_singleton_iff_inner_left.mpr (tangent_orthogonal_to_radius
      (atPatch.smoothAt.differentiableAt (by simp)) (atPatch.locally_mem.mono fun _ => sphere _) (axis index))
  intro hmem
  have h := mem_orthogonal_singleton_iff_inner_left.mp (ortho hmem)
  rw [real_inner_self_eq_norm_sq, unit] at h
  norm_num at h

theorem patchNormal_at (sphere : ∀ vec ∈ carrier, ‖vec‖ = 1) (atPatch : patch.At carrier point) :
    NormalAt patch (patchNormal patch.chart patch.base) := by
  let rows := rowsAt patch.chart patch.base
  have nonzero := cofactor_ne_zero (rows_independent sphere atPatch)
  have orth (index : Fin (dim + 1)) : ⟪rows index, direction (cofactor rows)⟫_ℝ = 0 := by
    rw [direction, real_inner_smul_right, cofactor_perp, mul_zero]
  refine ⟨?_, by simpa [rows, rowsAt, patchNormal] using orth 0,
    fun index => by simpa [rows, rowsAt, patchNormal] using orth index.succ⟩
  simp [patchNormal, direction, norm_smul, nonzero]

theorem smooth_patchNormal (sphere : ∀ vec ∈ carrier, ‖vec‖ = 1) (atPatch : patch.At carrier point) :
    ContDiffAt ℝ ∞ (patchNormal patch.chart) patch.base := by
  have hrow (row : Fin (dim + 1)) : ContDiffAt ℝ ∞ (fun base => rowsAt patch.chart base row) patch.base := by
    cases row using Fin.cases with
    | zero => simpa [rowsAt] using atPatch.smoothAt
    | succ index =>
      exact (atPatch.smoothAt.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := axis index))
  have hc : ContDiffAt ℝ ∞ (fun base => cofactor (rowsAt patch.chart base)) patch.base := by
    apply contDiffAt_euclidean.mpr
    intro index
    apply contDiffAt_const.mul
    apply Angular.contDiffAt_coordinateDet
    intro row col
    exact contDiffAt_euclidean.mp (hrow row) (index.succAbove col)
  have hn := cofactor_ne_zero (rows_independent sphere atPatch)
  exact ((hc.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hc

theorem unit_unique (sphere : ∀ vec ∈ carrier, ‖vec‖ = 1) (atPatch : patch.At carrier point)
    {left right : Space (dim + 2)} (hl : NormalAt patch left) (hr : NormalAt patch right) :
    right = left ∨ right = -left := by
  let rows := rowsAt patch.chart patch.base
  let line := (span ℝ (range rows))ᗮ
  have rank : Module.finrank ℝ line = 1 := by
    have eq := finrank_add_finrank_orthogonal (span ℝ (range rows))
    rw [finrank_span_eq_card (rows_independent sphere atPatch), Fintype.card_fin, finrank_euclideanSpace_fin] at eq
    dsimp only [line]; omega
  have mem {vec} (hn : NormalAt patch vec) : vec ∈ line := by
    have sub : span ℝ (range rows) ≤ (ℝ ∙ vec)ᗮ := by
      apply span_le.mpr
      rintro _ ⟨index, rfl⟩
      apply mem_orthogonal_singleton_iff_inner_left.mpr
      cases index using Fin.cases with
      | zero => exact hn.2.1
      | succ index => exact hn.2.2 index
    exact fun _ h => mem_orthogonal_singleton_iff_inner_left.mp (sub h)
  let unitLeft : line := ⟨left, mem hl⟩
  have nz : unitLeft ≠ 0 := fun h => (norm_ne_zero_iff.mp (hl.1 ▸ one_ne_zero)) (congrArg Subtype.val h)
  obtain ⟨scalar, heq⟩ := (finrank_eq_one_iff_of_nonzero' unitLeft nz).mp rank ⟨right, mem hr⟩
  have eq : scalar • left = right := congrArg Subtype.val heq
  have hnorm := congrArg norm eq
  rw [norm_smul, hl.1, hr.1, mul_one, Real.norm_eq_abs, abs_eq (by norm_num : (0:ℝ) ≤ 1)] at hnorm
  rcases hnorm with rfl | rfl <;> simp_all

theorem orthogonal_derivative {source : Type*} [NormedAddCommGroup source] [NormedSpace ℝ source]
    (atPatch : patch.At carrier point) {vec : Space (dim + 2)} (hn : NormalAt patch vec)
    {sample : source → Space (dim + 2)} {base : source} (hs : DifferentiableAt ℝ sample base)
    (heq : sample base = point) (inside : ∀ᶠ arg in 𝓝 base, sample arg ∈ carrier) (dir : source) :
    ⟪fderiv ℝ sample base dir, vec⟫_ℝ = 0 := by
  obtain ⟨coords, hc, smooth, agree⟩ := PatchCoordinates.smooth_local_coordinates atPatch
  have same : (patch.chart ∘ coords ∘ sample) =ᶠ[𝓝 base] sample := by
    filter_upwards [hs.continuousAt.tendsto.eventually (heq ▸ agree), inside] with arg harg ha
    exact harg ha
  have ds := (show DifferentiableAt ℝ coords (sample base) from heq ▸ smooth.differentiableAt (by simp)).comp base hs
  have hp : coords (sample base) = patch.base := heq ▸ hc
  have hpc : (coords ∘ sample) base = patch.base := hp
  rw [← same.fderiv_eq, fderiv_comp base (hpc ▸ atPatch.smoothAt.differentiableAt (by simp)) ds,
    ContinuousLinearMap.comp_apply, hpc]
  exact tangent_orthogonal_to_normal hn _

theorem transfer {other : Patch dim (dim + 2)} (atPatch : patch.At carrier point) (atOther : other.At carrier point)
    {vec : Space (dim + 2)} (hn : NormalAt patch vec) : NormalAt other vec :=
  ⟨hn.1, by rw [atOther.1, ← atPatch.1]; exact hn.2.1, fun index => orthogonal_derivative atPatch hn
    (atOther.smoothAt.differentiableAt (by simp)) atOther.1 atOther.locally_mem (axis index)⟩

end Cartan.RoundPatchNormalLine

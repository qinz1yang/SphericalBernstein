import Cartan.Lib.ReflectedAxialLift
import Cartan.Lib.RoundNormalPatchShell
import Cartan.Lib.RoundConstraintJets
import Cartan.Lib.RoundFrameTangentProjection
import Cartan.Lib.RoundPatchFieldExtension

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.AxialPatchCurvatureExtension

open Cartan.Round Cartan.Axial Cartan.FrameTangentProjection Cartan.PatchFieldExtension

def normalForm {amb : ℕ} (deriv : Space amb →L[ℝ] Space amb) : LinearMap.BilinForm ℝ (Space amb) :=
  -((innerₗ _).comp deriv.toLinearMap)

def directional {amb : ℕ} (point normal : Space amb) (deriv : Space amb →L[ℝ] Space amb) (vector : Space amb) : ℝ :=
  let tangent := project point normal vector
  normalForm deriv tangent tangent

def traceValue {amb : ℕ} (point normal : Space amb) (deriv : Space amb →L[ℝ] Space amb) : ℝ :=
  ∑ idx, directional point normal deriv (axis idx)

theorem curvature_eq {surface : Set (Cartan.Sphere 6)} {normal ambient : Space 7 → Space 7}
    (hn : UnitNormal 5 (inSpace surface) normal) {point : Space 7} {patch : Patch 5 7}
    (hp : patch.At (inSpace surface) point) (hd : DifferentiableAt ℝ ambient point)
    (agree : ambient =ᶠ[𝓝[inSpace surface] point] normal) :
    mean patch.chart patch.base (normal point) = traceValue point (normal point) (fderiv ℝ ambient point) ∧
    bending patch (normal point) = directional point (normal point) (fderiv ℝ ambient point) (axis (Fin.last 6)) := by
  have chartAgree := agree
  rw [← map_chart_nhds hp] at chartAgree
  obtain ⟨hbase, domain, hb, data⟩ := hp
  subst point
  let point := patch.chart patch.base
  let tangent := first patch.chart patch.base
  let deriv := fderiv ℝ ambient point
  let form := normalForm deriv
  have smooth := data.2.1.contDiffAt (data.1.mem_nhds hb)
  have chartDeriv := (smooth.differentiableAt (by simp)).hasFDerivAt
  have valid (coord) (hc : coord ∈ domain) :
      (⟨patch.chart, coord⟩ : Patch 5 7).At (inSpace surface) (patch.chart coord) := ⟨rfl, domain, hc, data⟩
  have normalAt := hn.2 point _ (valid patch.base hb)
  have unitChart (coord) (hc : coord ∈ domain) : ‖patch.chart coord‖ = 1 := by
    have hm : patch.chart coord ∈ patch.chart '' domain := ⟨coord, hc, rfl⟩
    obtain ⟨region, _, himage⟩ := data.2.2.2.2
    rw [himage] at hm
    obtain ⟨pos, _, hpos⟩ := hm.1
    rw [← hpos]
    exact mem_sphere_zero_iff_norm.mp pos.property
  have rr : ⟪point, point⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, unitChart _ hb, one_pow]
  have nn : ⟪normal point, normal point⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, normalAt.1, one_pow]
  have tr (idx) : ⟪tangent idx, point⟫_ℝ = 0 := tangent_orthogonal_to_radius chartDeriv.differentiableAt
    (Filter.mem_of_superset (data.1.mem_nhds hb) unitChart) (axis idx)
  have indep : LinearIndependent ℝ tangent := by
    change LinearIndependent ℝ ((fderiv ℝ patch.chart patch.base).toLinearMap ∘ axis)
    apply LinearIndependent.map' _ _ (LinearMap.ker_eq_bot.mpr (data.2.2.1 _ hb))
    have heq : axis = (EuclideanSpace.basisFun (Fin 5) ℝ : Fin 5 → Space 5) :=
      funext fun idx => (EuclideanSpace.basisFun_apply (Fin 5) ℝ idx).symm
    rw [heq]
    exact (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.linearIndependent
  change ∀ᶠ coord in 𝓝 patch.base, ambient (patch.chart coord) = normal (patch.chart coord) at chartAgree
  have agreeBase := chartAgree.self_of_nhds
  have entries (row col) : secondForm patch.chart patch.base (normal point) row col = form (tangent row) (tangent col) := by
    have orth : (fun coord => ⟪first patch.chart coord col, ambient (patch.chart coord)⟫_ℝ) =ᶠ[𝓝 patch.base] fun _ => (0 : ℝ) := by
      filter_upwards [chartAgree, data.1.mem_nhds hb] with coord hcoord hmem
      rw [hcoord]
      exact (hn.2 _ _ (valid coord hmem)).2.2 col
    have eqn := derivative_of_local_constant
      ((first_differentiableAt smooth col).hasFDerivAt.inner ℝ (hd.hasFDerivAt.comp patch.base chartDeriv)) orth (axis row)
    change ⟪tangent col, deriv (tangent row)⟫_ℝ + ⟪second patch.chart patch.base row col, ambient (patch.chart patch.base)⟫_ℝ = 0 at eqn
    rw [agreeBase, real_inner_comm (deriv (tangent row)) (tangent col)] at eqn
    change ⟪second patch.chart patch.base row col, normal point⟫_ℝ = -⟪deriv (tangent row), tangent col⟫_ℝ
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eqn)
  dsimp only [point] at entries
  constructor
  · have frame := codimensionTwo_frame_trace tangent point (normal point) form indep rr nn normalAt.2.1 tr normalAt.2.2
    change _ = ∑ idx, form (project point (normal point) (axis idx)) (project point (normal point) (axis idx))
    rw [show (∑ idx, form (project point (normal point) (axis idx)) (project point (normal point) (axis idx))) = _ from frame]
    simp only [mean, shape, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, entries]
    rfl
  · let vector : Space 7 := axis (Fin.last 6)
    have proj := tangentPart_eq point (normal point) vector indep rr nn normalAt.2.1 tr normalAt.2.2
    change _ = form (project point (normal point) vector) (project point (normal point) vector)
    rw [← proj]
    simp only [bending, tangentPart, entries, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro col _
    dsimp only [vector, tangent]
    ring

end Cartan.AxialPatchCurvatureExtension

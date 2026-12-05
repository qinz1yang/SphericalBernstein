import Cartan.Lib.RoundPatchTangentCoordinates
import Cartan.Lib.RoundSecondDerivativeRules

noncomputable section

open Cartan.Round Cartan.PatchCoordinates Cartan.PatchJets Filter Set Metric
open scoped InnerProductSpace Topology ContDiff

namespace Cartan.ConePatch

variable {dim size amb : ℕ} {surface : Set (Space amb)} {point normal : Space amb} {patch : Patch dim amb}

def chartForm (patch : Patch dim amb) (normal : Space amb) : LinearMap.BilinForm ℝ (Space dim) :=
  (fderiv ℝ (fderiv ℝ patch.chart) patch.base).toLinearMap₁₂.compr₂ (innerₗ _ normal)

def ambientForm (patch : Patch dim amb) (normal : Space amb) : LinearMap.BilinForm ℝ (Space amb) :=
  (chartForm patch normal).compl₁₂ (tangentReader patch).toLinearMap (tangentReader patch).toLinearMap

theorem chartForm_apply (left right : Space dim) : chartForm patch normal left right =
    ⟪fderiv ℝ (fderiv ℝ patch.chart) patch.base left right, normal⟫_ℝ := by
  change ⟪normal, _⟫_ℝ = _
  exact real_inner_comm ..

theorem chartForm_entry (atPatch : patch.At surface point) (row col : Fin dim) :
    chartForm patch normal (axis row) (axis col) = secondForm patch.chart patch.base normal row col := by
  rw [chartForm_apply, secondForm, second_hessian (chart_smooth atPatch)]

theorem ambientForm_entry (atPatch : patch.At surface point) (row col : Fin dim) :
    ambientForm patch normal (first patch.chart patch.base row) (first patch.chart patch.base col) =
      secondForm patch.chart patch.base normal row col := by
  change chartForm patch normal (tangentReader patch _) (tangentReader patch _) = _
  rw [reader_first atPatch, reader_first atPatch, chartForm_entry atPatch]

theorem ambientForm_vector (atPatch : patch.At surface point) (vec : Space amb) :
    ambientForm patch normal vec vec = ∑ row, ∑ col, tangentCoeffs patch.chart patch.base vec row *
      tangentCoeffs patch.chart patch.base vec col * secondForm patch.chart patch.base normal row col := by
  change chartForm patch normal (tangentReader patch vec) (tangentReader patch vec) = _
  simp only [reader_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← mul_assoc, chartForm_entry atPatch]
  rw [Finset.sum_comm]
  congr! 2 with row col
  ring

theorem norm_of_member {rd : ℕ} {source : Set (Cartan.Sphere (rd + 1))} {vec : Space (rd + 2)}
    (member : vec ∈ inSpace source) : ‖vec‖ = 1 := by
  obtain ⟨sp, _, rfl⟩ := member
  exact mem_sphere_zero_iff_norm.mp sp.property

theorem radial_orthogonal {source : Set (Cartan.Sphere (dim + 1))} {patch : Patch dim (dim + 2)}
    {point : Space (dim + 2)} (atPatch : patch.At (inSpace source) point) (idx : Fin dim) :
    ⟪first patch.chart patch.base idx, point⟫_ℝ = 0 := by
  rw [← atPatch.1]
  exact tangent_orthogonal_to_radius ((chart_smooth atPatch).differentiableAt (by simp))
    ((chart_mem atPatch).mono (fun _ hv => norm_of_member hv)) (axis idx)

private theorem factor_jets {field : Space size → Space amb} {coords : Space size → Space dim} {radius : Space size → ℝ}
    {base : Space size} (atPatch : patch.At surface point) (atNormal : NormalAt patch normal)
    (perp : ∀ idx, ⟪first patch.chart patch.base idx, point⟫_ℝ = 0)
    (smoothC : ContDiffAt ℝ ∞ coords base) (smoothR : ContDiffAt ℝ ∞ radius base)
    (center : coords base = patch.base)
    (factor : field =ᶠ[𝓝 base] fun coord => radius coord • (patch.chart ∘ coords) coord) :
    (∀ idx, ⟪first field base idx, normal⟫_ℝ = 0) ∧ ∀ row col,
      radius base * ⟪second field base row col, normal⟫_ℝ =
        ambientForm patch normal (first field base row) (first field base col) := by
  have hx := chart_smooth atPatch
  have hxc : ContDiffAt ℝ ∞ patch.chart (coords base) := center ▸ hx
  have compSmooth := hxc.comp base smoothC
  have compVal : (patch.chart ∘ coords) base = point := by simp only [Function.comp_apply, center, atPatch.1]
  have compD (idx) : first (patch.chart ∘ coords) base idx =
      fderiv ℝ patch.chart patch.base (first coords base idx) := by
    rw [first_comp (smoothC.differentiableAt (by simp)) (hxc.differentiableAt (by simp)), center]
  have tangent (vec) := tangent_orthogonal_to_normal atNormal vec
  have radiusNormal : ⟪point, normal⟫_ℝ = 0 := atPatch.1 ▸ atNormal.2.1
  have firstEq (idx) := (first_congr factor idx).trans
    (first_scale (smoothR.differentiableAt (by simp)) (compSmooth.differentiableAt (by simp)) idx)
  have readerEq (idx) : tangentReader patch (first field base idx) = radius base • first coords base idx := by
    rw [firstEq, compD, compVal, map_add, map_smul, map_smul, reader_leftInverse atPatch, reader_perp perp, smul_zero, add_zero]
  constructor
  · intro idx
    rw [firstEq, compD, compVal, inner_add_left, real_inner_smul_left, real_inner_smul_left, tangent, radiusNormal]
    ring
  · intro row col
    change _ = chartForm patch normal (tangentReader patch _) (tangentReader patch _)
    simp only [readerEq, map_smul, LinearMap.smul_apply, smul_eq_mul, chartForm_apply]
    rw [second_congr factor, second_scale smoothR compSmooth, second_comp smoothC hxc, center, compD, compD, compVal]
    simp only [inner_add_left, real_inner_smul_left, tangent, radiusNormal, mul_zero, zero_add, add_zero]

theorem normalized_cone_jets {field : Space size → Space amb} {base : Space size} {factor : ℝ}
    (atPatch : patch.At surface point) (atNormal : NormalAt patch normal)
    (perp : ∀ idx, ⟪first patch.chart patch.base idx, point⟫_ℝ = 0)
    (unit : ‖point‖ = 1) (positive : 0 < factor) (atBase : field base = factor • point)
    (smooth : ContDiffAt ℝ ∞ field base)
    (inSurface : ∀ᶠ coord in 𝓝 base, ‖field coord‖⁻¹ • field coord ∈ surface) :
    (∀ idx, ⟪first field base idx, normal⟫_ℝ = 0) ∧ ∀ row col,
      factor * ⟪second field base row col, normal⟫_ℝ =
        ambientForm patch normal (first field base row) (first field base col) := by
  have normBase : ‖field base‖ = factor := by rw [atBase, norm_smul, Real.norm_eq_abs, abs_of_pos positive, unit, mul_one]
  have nonzero : field base ≠ 0 := norm_pos_iff.mp (normBase ▸ positive)
  let recover := fun coord => ‖field coord‖⁻¹ • field coord
  have normSmooth := smooth.norm ℝ nonzero
  have recSmooth : ContDiffAt ℝ ∞ recover base := (normSmooth.inv (normBase ▸ positive.ne')).smul smooth
  have recBase : recover base = point := by
    rw [show recover base = ‖field base‖⁻¹ • field base from rfl, normBase, atBase, smul_smul, inv_mul_cancel₀ positive.ne', one_smul]
  obtain ⟨coords, hc, cs, inverse⟩ := smooth_local_coordinates atPatch
  have cs' : ContDiffAt ℝ ∞ coords (recover base) := recBase ▸ cs
  have backEq : ∀ᶠ coord in 𝓝 base, recover coord ∈ surface → patch.chart (coords (recover coord)) = recover coord :=
    recSmooth.continuousAt (recBase ▸ inverse)
  have normNear : ∀ᶠ coord in 𝓝 base, ‖field coord‖ ≠ 0 := normSmooth.continuousAt.eventually_ne (normBase ▸ positive.ne')
  have eqNear : field =ᶠ[𝓝 base] fun coord => ‖field coord‖ • (patch.chart ∘ (coords ∘ recover)) coord := by
    filter_upwards [inSurface, backEq, normNear] with coord inside eqn nz
    simp only [Function.comp_apply, eqn inside, recover, smul_smul, mul_inv_cancel₀ nz, one_smul]
  simpa only [normBase] using factor_jets atPatch atNormal perp (cs'.comp base recSmooth) normSmooth
    (show (coords ∘ recover) base = patch.base by rw [Function.comp_apply, recBase, hc]) eqNear

end Cartan.ConePatch

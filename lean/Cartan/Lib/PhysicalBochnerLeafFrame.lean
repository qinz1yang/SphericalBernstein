import Cartan.Lib.PhysicalBochnerPrincipalData
import Cartan.Lib.PhysicalBochnerFiberRates
import Cartan.Lib.RoundNormalSetup

noncomputable section

open Set InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace Cartan.PhysicalBochnerLeafFrame

open PhysicalBochnerPrincipalData PhysicalBochnerTubeDifferential PhysicalBochnerSurfaceTrace
open PhysicalDistanceBochnerForms PhysicalChordGauge PhysicalDistanceMassForms Round ParallelFiber
open EuclidVar.Analysis.GeometricMeasure.Submanifold

theorem diagonal_bound {dim amb : ℕ} {frame : Fin dim → Vec amb} (orth : Orthonormal ℝ frame)
    {value : Fin dim → ℝ} {cap : ℝ} (bound : ∀ slot, |value slot| ≤ cap) (positive : 0 ≤ cap)
    (left right : Vec amb) : |∑ slot, ⟪frame slot, left⟫_ℝ * value slot * ⟪frame slot, right⟫_ℝ| ≤
      cap * ‖left‖ * ‖right‖ := by
  have bessel (vec : Vec amb) : √(∑ slot, |⟪frame slot, vec⟫_ℝ| ^ 2) ≤ ‖vec‖ := by
    rw [Real.sqrt_le_iff]
    exact ⟨norm_nonneg _, by simpa only [Real.norm_eq_abs] using orth.sum_inner_products_le (s := Finset.univ) vec⟩
  calc
    _ ≤ ∑ slot, |⟪frame slot, left⟫_ℝ * value slot * ⟪frame slot, right⟫_ℝ| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ slot, cap * (|⟪frame slot, left⟫_ℝ| * |⟪frame slot, right⟫_ℝ|) := by
      apply Finset.sum_le_sum
      intro slot _
      rw [abs_mul, abs_mul, ← mul_assoc, mul_comm cap]; gcongr; exact bound slot
    _ ≤ cap * (√(∑ slot, |⟪frame slot, left⟫_ℝ| ^ 2) * √(∑ slot, |⟪frame slot, right⟫_ℝ| ^ 2)) := by
      rw [← Finset.mul_sum]; gcongr
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := by rw [mul_assoc]; gcongr <;> apply bessel

theorem bounds_of_spectrum {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    {distance : Vec (dim + 6) → ℝ} (row : dim = 4 ∨ dim = 6) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (coord : TubeCoordinate dim center normal distance) (allFeet : ∀ base ∈ centerSet dim center,
      HasSpectrum dim center distance base) : LeafBounds dim center normal distance := by
  intro base member
  obtain ⟨frame, curv, orth, tangent, eigen, pot, trace⟩ := allFeet base member
  let op := fderiv ℝ (gradient distance)
  have tr : centerTrace dim center normal base = fiberTrace curv := by
    rw [center_trace_formula row tube coord member, frame_trace orth tangent
      (by rw [SlabGaugeTangentGeometry.tangent_finrank (center_charts row tube) member]; simp)]
    simp [fiberTrace, eigen, real_inner_smul_right, real_inner_self_eq_norm_sq, orth.1]
  refine ⟨tr ▸ trace, ?_⟩
  intro angle small
  let point := normalPoint base (normal base) angle
  let ray := normalDirection base (normal base) angle
  let part (vec : Vec (dim + 6)) := vec - ⟪ray, vec⟫_ℝ • ray
  have inside : |angle| < 1 / 4096 := lt_of_le_of_lt small (by norm_num)
  obtain ⟨factor, hs, rateTrace⟩ := PhysicalBochnerFiberRates.parallel_bounds row pot small
  have normBase := center_unit member
  obtain ⟨normNormal, baseNormal⟩ := tube.unit base member
  have rev : ⟪normal base, base⟫_ℝ = 0 := inner_eq_zero_symm.mp baseNormal
  have pointUnit : ‖point‖ = 1 := RoundVar.norm_normalPoint normBase normNormal baseNormal angle
  have rayUnit : ‖ray‖ = 1 := by
    have equal : ray = normalPoint (normal base) (-base) angle := by simp [ray, normalPoint, normalDirection, add_comm]
    rw [equal]; exact RoundVar.norm_normalPoint normNormal (by simpa using normBase) (by simp [rev]) _
  have pointRay : ⟪point, ray⟫_ℝ = 0 := by
    simp [point, ray, normalPoint, normalDirection, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, rev, baseNormal, real_inner_self_eq_norm_sq, normBase, normNormal]; ring
  have basePerp (slot) := radial_perp (surface := centerSet dim center) (fun _ hm => center_unit hm) (tangent slot)
  have normalPerp (slot) := center_normal_perp coord member (tangent slot)
  have pointPerp (slot) : ⟪point, frame slot⟫_ℝ = 0 := by simp [point, normalPoint, inner_add_left,
    real_inner_smul_left, basePerp, normalPerp]
  have rayPerp (slot) : ⟪ray, frame slot⟫_ℝ = 0 := by simp [ray, normalDirection, inner_add_left,
    real_inner_smul_left, basePerp, normalPerp]
  have rayEigen : op point ray = -point := ray_rate coord member inside
  have parallelEigen (slot) : op point (frame slot) = rate curv angle slot • frame slot := by
    have step := leaf_rate coord member (tangent slot) inside
    rw [eigen] at step
    simp only [normalPoint, normalDirection, smul_smul, ← add_smul] at step
    change op point ((Real.cos angle + Real.sin angle * -curv slot) • frame slot) =
      (-Real.sin angle + Real.cos angle * -curv slot) • frame slot at step
    have facEq : Real.cos angle + Real.sin angle * -curv slot = parallelFactor curv angle slot := by
      unfold parallelFactor; ring
    rw [facEq, map_smul] at step
    have cancel := congrArg (fun vec : Vec (dim + 6) => (parallelFactor curv angle slot)⁻¹ • vec) step
    simp only [smul_smul, inv_mul_cancel₀ (factor slot).ne', one_smul] at cancel
    rw [cancel]; congr 1; unfold rate; ring
  have rateBound (slot) : |rate curv angle slot| ≤ shapeCap dim := by
    have capPos : 0 ≤ shapeCap dim := by unfold shapeCap; split <;> norm_num
    have term := Finset.single_le_sum (s := Finset.univ) (f := fun idx => rate curv angle idx ^ 2)
      (fun idx _ => sq_nonneg _) (Finset.mem_univ slot)
    nlinarith only [hs, term, capPos, sq_abs (rate curv angle slot)]
  let sphereSet := Metric.sphere (0 : Vec (dim + 6)) 1
  let basisVec : Fin (dim + 4 + 1) → Vec (dim + 6) := Matrix.vecCons ray frame
  have totalOrth : Orthonormal ℝ basisVec := orthonormal_vecCons_iff.mpr ⟨rayUnit, rayPerp, orth⟩
  have sphereMem : point ∈ sphereSet := mem_sphere_zero_iff_norm.mpr pointUnit
  have tanOf {vec} (perp : ⟪point, vec⟫_ℝ = 0) : vec ∈ tangentSpaceT sphereSet point := by
    rw [sphere_tangent (dim := dim + 5) pointUnit]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr perp
  have totalTan (slot) : basisVec slot ∈ tangentSpaceT sphereSet point :=
    Fin.cases (tanOf pointRay) (fun idx => tanOf (pointPerp idx)) slot
  have count : Fintype.card (Fin (dim + 4 + 1)) = Module.finrank ℝ (tangentSpaceT sphereSet point) := by
    rw [SlabGaugeTangentGeometry.tangent_finrank (sphere_charts (dim + 5)) sphereMem]; simp
  have lap : testLaplacian sphereSet distance point = ∑ idx, rate curv angle idx := by
    have normalTerm : fderiv ℝ distance point (meanCurvatureT sphereSet point) = 0 := by
      rw [← inner_gradient_left, (coord.2 base member angle inside).2]
      exact sphere_mean_pair (dim := dim + 5) pointUnit pointRay
    unfold testLaplacian
    rw [normalTerm, add_zero]
    simp_rw [hessian_pairing coord.1, real_inner_comm _ (fderiv ℝ (gradient distance) point _)]
    rw [frame_trace totalOrth totalTan count, Fin.sum_univ_succ]
    change ⟪ray, op point ray⟫_ℝ + ∑ slot, ⟪frame slot, op point (frame slot)⟫_ℝ = _
    simp [rayEigen, parallelEigen, real_inner_smul_right, real_inner_self_eq_norm_sq, orth.1,
      (inner_eq_zero_symm.mp pointRay)]
  refine ⟨?_, ?_⟩
  · change |testLaplacian sphereSet distance point + centerTrace dim center normal base| ≤ _
    rwa [lap, tr]
  · intro left right hleft hright
    change ⟪point, right⟫_ℝ = 0 at hright
    obtain ⟨basis, basisEq⟩ := subspace_basis totalOrth totalTan count
    let vec : tangentSpaceT sphereSet point := ⟨left, tanOf hleft⟩
    have expand := congrArg (tangentSpaceT sphereSet point).subtype (basis.sum_repr' vec)
    simp only [map_sum, map_smul, Submodule.subtype_apply, Submodule.coe_inner, basisEq] at expand
    rw [Fin.sum_univ_succ] at expand
    change ⟪ray, left⟫_ℝ • ray + ∑ slot, ⟪frame slot, left⟫_ℝ • frame slot = left at expand
    have coeff (arg) (slot) : ⟪frame slot, part arg⟫_ℝ = ⟪frame slot, arg⟫_ℝ := by
      simp [part, inner_sub_right, real_inner_smul_right, (inner_eq_zero_symm.mp (rayPerp slot))]
    change |fderiv ℝ (fderiv ℝ distance) point left right| ≤ shapeCap dim * ‖part left‖ * ‖part right‖
    rw [hessian_pairing coord.1]
    change |⟪op point left, right⟫_ℝ| ≤ _
    conv_lhs => rw [← expand]
    simp only [map_add, map_smul, map_sum, rayEigen, parallelEigen, inner_add_left, sum_inner,
      real_inner_smul_left, inner_neg_left, hright, neg_zero, mul_zero, zero_add, ← mul_assoc]
    simpa only [coeff] using diagonal_bound orth rateBound (by unfold shapeCap; split <;> norm_num)
      (part left) (part right)

end Cartan.PhysicalBochnerLeafFrame

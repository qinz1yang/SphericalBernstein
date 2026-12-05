import Cartan.Lib.OddSphericalPoincare
import Cartan.Lib.EquatorRotationSlopeTrace
import Cartan.Lib.EquatorLatitudeSymmetry
import Cartan.Lib.EquatorSignedSeam

noncomputable section

open Set Filter MeasureTheory Metric
open scoped InnerProductSpace

namespace Cartan.Polar

open Cartan.Round Latitude

private def equatorLift (size : ℕ) : Vec size →ₗᵢ[ℝ] Vec (size+1) where
  toFun := Latitude.lift
  map_add' x y := by
    apply PiLp.ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Latitude.lift, appendReal]
  map_smul' c x := by
    apply PiLp.ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Latitude.lift, appendReal]
  norm_map' := Latitude.norm_lift

private theorem lift_axis {size : ℕ} (i : Fin size) :
    equatorLift size (axis i) = axis i.castSucc := by
  apply PiLp.ext
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j <;>
    simp [equatorLift, Latitude.lift, appendReal, axis, PiLp.single_apply, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last i)]

private theorem antipode_action {dim : ℕ} (p : Vec (dim+6)) :
    ∃ orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ, act 1 orthogonal (reflection dim p) = -p := by
  let flip : Matrix.orthogonalGroup (Fin dim) ℝ :=
    ⟨-(1 : Matrix (Fin dim) (Fin dim) ℝ), (Matrix.mem_orthogonalGroup_iff _ _).mpr (by simp)⟩
  refine ⟨flip, ?_⟩
  obtain ⟨⟨vector, matrix, scalar⟩, rfl⟩ := (blockVector dim).surjective p
  rw [reflection_blockVector, act_blockVector, ← map_neg]
  apply congrArg (blockVector dim)
  change ((-(1 : Matrix (Fin dim) (Fin dim) ℝ)).mulVec vector, conjugate 1 (-matrix), -scalar) = (-vector, -matrix, -scalar)
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Prod.mk.injEq, true_and, and_true]
  apply Subtype.ext
  change (1 : Mat) * _ * (1 : Mat).transpose = _
  simp

private theorem horizontal_energy {dim : ℕ} (field : Vec (dim+6) → ℝ) (point : Vec (dim+5))
    (unit : ‖point‖ = 1) (smooth : DifferentiableAt ℝ field (Latitude.lift point)) :
    equatorEnergyDensity dim field (Latitude.lift point) = SphericalAverage.energy (field ∘ Latitude.lift) point := by
  let deriv := fderiv ℝ field (Latitude.lift point)
  let flat := fderiv ℝ (field ∘ Latitude.lift) point
  have derivEq : flat = deriv.comp (equatorLift (dim+5)).toContinuousLinearMap :=
    (smooth.hasFDerivAt.comp point (equatorLift (dim+5)).toContinuousLinearMap.hasFDerivAt).fderiv
  have coefficient (idx : Fin (dim+5)) : flat (axis idx) = deriv (axis idx.castSucc) := by
    rw [derivEq, ContinuousLinearMap.comp_apply]; exact congrArg deriv (lift_axis idx)
  have baseCoord (i : Fin (dim+5)) : (Latitude.lift point) i.castSucc = point i := by simp [Latitude.lift, appendReal]
  have term (i j : Fin (dim+5)) : equatorRotationDeriv i j field (Latitude.lift point) =
      point i * flat (axis j) - point j * flat (axis i) := by
    simp [equatorRotationDeriv, baseCoord, coefficient, deriv]
  have posSum : ∑ i, point i ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq point
    simpa [unit, Real.norm_eq_abs, sq_abs] using h.symm
  let basis := EuclideanSpace.basisFun (Fin (dim+5)) ℝ
  let grad := (InnerProductSpace.toDual ℝ _).symm flat
  have squareSum : ∑ i, flat (axis i) ^ 2 = ‖flat‖ ^ 2 := by
    have h := basis.sum_sq_inner_left grad
    have ev (i : Fin (dim+5)) : ⟪grad, basis i⟫_ℝ = flat (axis i) := by
      change (InnerProductSpace.toDual ℝ _ grad) (basis i) = _
      simp [grad, basis, EuclideanSpace.basisFun_apply, axis]
    simpa only [ev, show ‖grad‖ = ‖flat‖ from (InnerProductSpace.toDual ℝ _).symm.norm_map _] using h
  have dotSum : ∑ i, point i * flat (axis i) = flat point := by
    have expand := congrArg flat (basis.toBasis.sum_repr point)
    simpa [basis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis] using expand
  unfold equatorEnergyDensity equatorSlopeSq
  simp_rw [term]
  rw [EquatorLatitudeArea.rotation_square_sum, posSum, squareSum, dotSum, one_mul]
  simp [SphericalAverage.energy, flat]

private def liftSphere (dim : ℕ) (p : Sphere (dim+4)) : Sphere (dim+5) :=
  ⟨Latitude.lift p.val, mem_sphere_zero_iff_norm.mpr ((Latitude.norm_lift _).trans (mem_sphere_zero_iff_norm.mp p.property))⟩

private theorem isometry_liftSphere (dim : ℕ) : Isometry (liftSphere dim) := fun x y =>
  (equatorLift (dim+5)).isometry x.val y.val

private theorem range_liftSphere (dim : ℕ) : range (liftSphere dim) = equator dim := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact Latitude.scalar_lift q.val
  · intro hp
    have mem : p.val ∈ inSpace (equator dim) := ⟨p, hp, rfl⟩
    refine ⟨⟨Latitude.front p.val, mem_sphere_zero_iff_norm.mpr (Latitude.norm_front mem)⟩, ?_⟩
    exact Subtype.ext (Latitude.lift_front mem)

theorem equator_energy_nonneg {dim : ℕ} (field : Vec (dim+6) → ℝ)
    (finite : area (equator dim) < ⊤) (test : SignedEquatorTest dim field)
    (smooth : ∀ point ∈ inSpace (equator dim), ContDiffAt ℝ 1 field point) :
    0 ≤ equatorIntegral dim (equatorEnergyDensity dim field) := by
  let embed := liftSphere dim
  have iso := isometry_liftSphere dim
  have image := range_liftSphere dim
  have measureMap := iso.map_hausdorffMeasure (d := (dim : ℝ) + 4) (Or.inl (by positivity))
  rw [image] at measureMap
  have whole : (μH[((dim+4 : ℕ) : ℝ)] : Measure (Sphere (dim+4))) univ < ⊤ := by
    have hm := congrArg (fun mu : Measure (Sphere (dim+5)) => mu univ) measureMap
    rw [Measure.map_apply iso.continuous.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] at hm
    simpa [hm, area] using finite
  let flatField := field ∘ (@Latitude.lift (dim+5))
  have regular (p : Vec (dim+5)) (hp : ‖p‖ = 1) : ContDiffAt ℝ 1 flatField p :=
    (smooth _ (Latitude.lift_mem hp)).comp p (Latitude.lift_smooth.of_le (by simp)).contDiffAt
  have odd (p : Vec (dim+5)) (hp : ‖p‖ = 1) : flatField (-p) = -flatField p := by
    have member := Latitude.lift_mem (dim := dim) hp
    obtain ⟨flip, he⟩ := antipode_action (Latitude.lift p)
    have hi := test.2.2.1 1 flip _ (Latitude.reflection_mem_base member)
    rw [he, test.2.2.2 _ member] at hi
    change field (equatorLift (dim+5) (-p)) = -field (equatorLift (dim+5) p)
    rw [map_neg]
    exact hi
  have nonnegative := SphericalAverage.odd_sphere_energy_nonneg flatField regular odd whole
  change 0 ≤ ∫ point : Sphere (dim+5), equatorEnergyDensity dim field point.val
      ∂(μH[(dim : ℝ) + 4].restrict (equator dim))
  rw [← measureMap, iso.isClosedEmbedding.measurableEmbedding.integral_map]
  have density (p : Sphere (dim+4)) := horizontal_energy field p.val (mem_sphere_zero_iff_norm.mp p.property)
    ((smooth _ (Latitude.lift_mem (mem_sphere_zero_iff_norm.mp p.property))).differentiableAt_one)
  simpa only [Nat.cast_add, Nat.cast_ofNat, flatField, Function.comp_def, embed, liftSphere, density] using nonnegative

end Cartan.Polar

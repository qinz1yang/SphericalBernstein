import Cartan.Lib.PhysicalCenterHausdorffEnergy
import Cartan.Lib.EquatorMeridianNormalCalculus

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace

namespace Cartan.SignedTraceTangentIsometry

open EuclidVar.Analysis.GeometricMeasure.Submanifold

variable {ambient : Type*} [NormedAddCommGroup ambient] [InnerProductSpace ℝ ambient]
  [FiniteDimensional ℝ ambient] {carrier : Set ambient} {point vector : ambient}

omit [FiniteDimensional ℝ ambient] in
theorem map_tangent (motion : ambient ≃ₗᵢ[ℝ] ambient) (preserves : MapsTo motion carrier carrier)
    (member : vector ∈ tangentSpaceT carrier point) : motion vector ∈ tangentSpaceT carrier (motion point) := by
  change vector ∈ Submodule.span ℝ _ at member
  refine Submodule.span_induction (p := fun vec _ => motion vec ∈ tangentSpaceT carrier (motion point))
    ?_ (by simp) (fun _ _ _ _ left right => by simpa using Submodule.add_mem _ left right)
    (fun scalar _ _ inside => by simpa using Submodule.smul_mem _ scalar inside) member
  rintro vel ⟨curve, smooth, maps, origin, derivative⟩
  apply Submodule.subset_span
  exact ⟨motion ∘ curve, motion.toContinuousLinearEquiv.contDiff.comp_contDiffOn smooth,
    preserves.comp maps, congrArg motion origin,
    motion.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 derivative⟩

omit [FiniteDimensional ℝ ambient] in
theorem differential_trace {left right : ambient → ℝ} (regLeft : DifferentiableAt ℝ left point)
    (regRight : DifferentiableAt ℝ right point) (agree : EqOn left right carrier)
    (member : vector ∈ tangentSpaceT carrier point) :
    fderiv ℝ left point vector = fderiv ℝ right point vector := by
  change vector ∈ Submodule.span ℝ _ at member
  refine Submodule.span_induction (p := fun vec _ => fderiv ℝ left point vec = fderiv ℝ right point vec)
    ?_ (by simp) (fun _ _ _ _ first second => by simp only [map_add, first, second])
    (fun scalar _ _ equal => by simp only [map_smul, equal]) member
  rintro vel ⟨curve, _, maps, origin, derivative⟩
  have eqn : left ∘ curve =ᶠ[𝓝 0] right ∘ curve := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with time inside
    exact agree (maps inside)
  exact ((regLeft.hasFDerivAt.comp_hasDerivAt_of_eq 0 derivative origin.symm).congr_of_eventuallyEq eqn.symm).unique
    (regRight.hasFDerivAt.comp_hasDerivAt_of_eq 0 derivative origin.symm)

def tangentialGradient (carrier : Set ambient) (field : ambient → ℝ) (point : ambient) :=
  tangentProjectionT carrier point (gradient field point)

theorem tangentialGradient_mem (field : ambient → ℝ) :
    tangentialGradient carrier field point ∈ tangentSpaceT carrier point :=
  Submodule.starProjection_apply_mem ..

theorem tangentialGradient_pair (field : ambient → ℝ) (member : vector ∈ tangentSpaceT carrier point) :
    ⟪tangentialGradient carrier field point, vector⟫_ℝ = fderiv ℝ field point vector := by
  have orth := Submodule.starProjection_inner_eq_zero (K := tangentSpaceT carrier point) (gradient field point) vector member
  rw [inner_sub_left, sub_eq_zero, inner_gradient_left] at orth
  exact orth.symm

theorem tangentialGradient_transform (motion : ambient ≃ₗᵢ[ℝ] ambient) (imageEq : motion '' carrier = carrier)
    (field : ambient → ℝ) (regular : Differentiable ℝ field) (character : ℝ)
    (trace : ∀ pos ∈ carrier, field (motion pos) = character * field pos) (point : ambient) :
    tangentialGradient carrier field (motion point) = character • motion (tangentialGradient carrier field point) := by
  have preserve : MapsTo motion carrier carrier := mapsTo_image motion carrier |>.mono_right imageEq.subset
  have inverse : MapsTo motion.symm carrier carrier := by
    intro pos hp
    obtain ⟨pre, hpre, rfl⟩ := imageEq.symm ▸ hp
    simpa using hpre
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.smul_mem _ _ (map_tangent motion preserve (tangentialGradient_mem field))
  intro vel hv
  let pre := motion.symm vel
  have hpre : pre ∈ tangentSpaceT carrier point := by simpa [pre] using map_tangent motion.symm inverse hv
  have move : motion pre = vel := motion.apply_symm_apply _
  have left := (regular (motion point)).hasFDerivAt.comp point motion.toContinuousLinearEquiv.hasFDerivAt
  have right := (regular point).hasFDerivAt.const_mul character
  have diff := differential_trace left.differentiableAt right.differentiableAt trace hpre
  change fderiv ℝ (field ∘ motion) point pre = fderiv ℝ (fun pos => character * field pos) point pre at diff
  rw [left.fderiv, right.fderiv] at diff
  rw [inner_sub_left, inner_gradient_left, ← move, real_inner_smul_left, motion.inner_map_map,
    tangentialGradient_pair field hpre, sub_eq_zero]
  exact diff

open PhysicalDistanceSchauder PhysicalHessianEnergyCore PhysicalCenterHausdorffEnergy

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem rotated_gradient (tube : PhysicalSignedTube.SignedTube dim center normal) (test : Test dim center)
    (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ)
    (point : Vec (dim + 6)) : tangentialGradient (centerSet dim center) test.val (act rotation orthogonal point) =
      act rotation orthogonal (tangentialGradient (centerSet dim center) test.val point) := by
  have reg : PhysicalDistanceHomotopy.SignedC2 dim center test.val := test.property
  have eqn := tangentialGradient_transform (carrier := centerSet dim center)
    (EquatorMeridianNormalCalculus.actionEquiv rotation orthogonal) (tube.invariantImage rotation orthogonal)
    test.val (reg.regular.differentiable (by decide)) 1
    (fun pos inside => (reg.rotated rotation orthogonal pos inside).trans (one_mul _).symm) point
  rw [one_smul] at eqn
  exact eqn

theorem density_symmetries (tube : PhysicalSignedTube.SignedTube dim center normal) (test : Test dim center) :
    (∀ rotation orthogonal point, point ∈ centerSet dim center →
      testDensity test (act rotation orthogonal point) = testDensity test point) ∧
    ∀ point ∈ centerSet dim center, testDensity test (reflection dim point) = testDensity test point := by
  have reg : PhysicalDistanceHomotopy.SignedC2 dim center test.val := test.property
  constructor
  · intro rotation orthogonal point hp
    change _ ^ 2 + ‖tangentialGradient _ _ _‖ ^ 2 = _
    rw [reg.rotated rotation orthogonal point hp, rotated_gradient tube]
    exact congrArg (test.val point ^ 2 + · ^ 2) ((EquatorMeridianNormalCalculus.actionEquiv rotation orthogonal).norm_map _)
  · intro point hp
    have imageEq : reflection dim '' centerSet dim center = centerSet dim center := by
      calc
        _ = Subtype.val '' (sigma '' PhysicalSignedTube.surface dim center) := by
          change reflection dim '' (Subtype.val '' _) = _
          rw [image_image, image_image]
          rfl
        _ = _ := congrArg (Subtype.val '' ·) tube.reflectedImage
    have changeGrad := tangentialGradient_transform (reflection dim) imageEq test.val
      (reg.regular.differentiable (by decide)) (-1)
      (fun pos inside => by simpa only [neg_one_mul] using reg.reflected pos inside) point
    change _ ^ 2 + ‖tangentialGradient _ _ _‖ ^ 2 = _
    rw [reg.reflected point hp, changeGrad, neg_one_smul, norm_neg, LinearIsometryEquiv.norm_map, neg_sq]
    rfl

end Cartan.SignedTraceTangentIsometry

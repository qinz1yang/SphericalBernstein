import Cartan.Lib.AngularBochnerRegularity
import Cartan.Lib.AngularContactProjectionTrace

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace Cartan.CylinderAntipodalTrace

open AngularCylinder

variable {size : ℕ}

def antipode : Point size →L[ℝ] Point size :=
  (ContinuousLinearMap.fst ℝ ℝ (Vector size)).prod (-(ContinuousLinearMap.snd ℝ ℝ (Vector size)))

theorem antipode_apply (point : Point size) : antipode point = (point.1, -point.2) := rfl

theorem twice (point : Point size) : antipode (antipode point) = point := by simp [antipode_apply]

theorem pair_map (left right : Point size) : pairing (antipode left) (antipode right) = pairing left right := by
  simp [pairing, antipode_apply]

theorem tangent_map (point vec : Point size) : tangent (antipode point) (antipode vec) = antipode (tangent point vec) := by
  simp [tangent, antipode_apply, smul_neg, neg_sub]; abel

theorem tangent_iff (point vec : Point size) : IsCylTangent (antipode point) (antipode vec) ↔ IsCylTangent point vec := by
  simp [IsCylTangent, antipode_apply]

def DeterminesDifferentials (samples : Set (Point size)) : Prop :=
  ∀ point ∈ samples, ∀ field : Point size → ℝ, DifferentiableAt ℝ field point →
    (∀ pos ∈ samples, field pos = 0) → ∀ vec, IsCylTangent point vec → fderiv ℝ field point vec = 0

private theorem vector_derivative {samples : Set (Point size)} (detect : DeterminesDifferentials samples)
    {point : Point size} (member : point ∈ samples) {field : Point size → Point size}
    {derivative : Point size →L[ℝ] Point size} (jet : HasFDerivAt field derivative point)
    (zero : ∀ pos ∈ samples, field pos = 0) {vec : Point size} (tangential : IsCylTangent point vec) :
    derivative vec = 0 := by
  let test := dotLinear (derivative vec)
  have scalar := test.hasFDerivAt.comp point jet
  have result := detect point member (test ∘ field) scalar.differentiableAt
    (fun pos inside => by simp [Function.comp_apply, zero pos inside]) vec tangential
  rw [scalar.fderiv] at result
  exact eq_zero_of_dot_self result

theorem odd_parallelTrace {samples : Set (Point size)} (detect : DeterminesDifferentials samples)
    {field : Point size → ℝ} (unit : ∀ point ∈ samples, ‖point.2‖ = 1)
    (regular : ∀ point ∈ samples, ContDiffAt ℝ ∞ field point ∧ ContDiffAt ℝ ∞ field (antipode point))
    (odd : ∀ point ∈ samples, field (antipode point) = -field point)
    (drift : ℝ → ℝ) {point : Point size} (member : point ∈ samples) :
    parallelTrace drift field (antipode point) = -parallelTrace drift field point := by
  let error := fun pos => grad field pos + antipode (grad field (antipode pos))
  have vanishes (pos : Point size) (inside : pos ∈ samples) : error pos = 0 := by
    have left := ((regular pos inside).1.differentiableAt (by simp)).hasFDerivAt
    have right := ((regular pos inside).2.differentiableAt (by simp)).hasFDerivAt
    have sumJet := left.add (right.comp pos antipode.hasFDerivAt)
    have mirroredUnit : ‖(antipode pos).2‖ = 1 := by simp [antipode_apply, unit pos inside]
    have back := (tangent_iff (antipode pos) (grad field (antipode pos))).mpr (grad_mem mirroredUnit _)
    rw [twice] at back
    have tangentError : IsCylTangent pos (error pos) := (grad_mem (unit pos inside) _).add back
    have result := detect pos inside _ sumJet.differentiableAt
      (fun arg mem => by change field arg + field (antipode arg) = 0; rw [odd arg mem, add_neg_cancel])
      (error pos) tangentError
    rw [sumJet.fderiv] at result
    apply eq_zero_of_dot_self
    calc pairing (error pos) (error pos) = pairing (grad field pos) (error pos) +
          pairing (grad field (antipode pos)) (antipode (error pos)) := by
            change pairing (grad field pos + antipode (grad field (antipode pos))) (error pos) = _
            rw [dot_add_left, ← pair_map (antipode (grad field (antipode pos))) (error pos), twice]
         _ = 0 := by
           rw [dot_grad left.differentiableAt tangentError, dot_grad right.differentiableAt ((tangent_iff ..).mpr tangentError)]
           exact result
  have gradEq : grad field (antipode point) = -antipode (grad field point) := by
    have eqn := congrArg antipode (vanishes point member)
    change antipode (grad field point + antipode (grad field (antipode point))) = antipode 0 at eqn
    rw [map_add, twice, map_zero] at eqn
    exact eq_neg_of_add_eq_zero_right eqn
  have first := ((gradSmoothAt (regular point member).1).differentiableAt (by simp)).hasFDerivAt
  have second := ((gradSmoothAt (regular point member).2).differentiableAt (by simp)).hasFDerivAt
  have joint := first.add (antipode.hasFDerivAt.comp point (second.comp point antipode.hasFDerivAt))
  have hessEq (left right : Point size) : hessian field (antipode point) (antipode left) (antipode right) =
      -hessian field point left right := by
    have zero := vector_derivative detect member (field := error) joint vanishes (tangent_mem (unit point member) left)
    change fderiv ℝ (grad field) point (tangent point left) + antipode
      (fderiv ℝ (grad field) (antipode point) (antipode (tangent point left))) = 0 at zero
    have mirror := congrArg antipode zero
    rw [map_add, twice, map_zero] at mirror
    rw [hessian, hessian, tangent_map, tangent_map, eq_neg_of_add_eq_zero_right mirror]
    simp [pairing, antipode_apply]; ring
  have lenEq : length (grad field (antipode point)) = length (grad field point) := by
    rw [gradEq]; simp [length, pairing, antipode_apply]
  have normEq : unitNormal field (antipode point) = -antipode (unitNormal field point) := by
    unfold unitNormal
    rw [lenEq, gradEq, map_smul, smul_neg]
  have projEq (vec : Point size) : levelProjection field (antipode point) (antipode vec) =
      antipode (levelProjection field point vec) := by
    simp only [levelProjection, tangent_map, normEq, map_sub, map_smul]
    have pairNeg (first last : Point size) : pairing first (-last) = -pairing first last := by
      simp [pairing]; ring
    rw [pairNeg, pair_map, neg_smul, smul_neg, neg_neg]
  let entry := fun pos vec => hessian field pos (levelProjection field pos vec) (levelProjection field pos vec)
  have entryEq (vec : Point size) : entry (antipode point) (antipode vec) = -entry point vec := by
    dsimp only [entry]; rw [projEq, hessEq]
  have timeEq : entry (antipode point) (1,0) = -entry point (1,0) := by
    simpa [antipode_apply] using entryEq ((1,0) : Point size)
  have angularEq (index : Fin size) : entry (antipode point) (0,EuclideanSpace.single index 1) =
      -entry point (0,EuclideanSpace.single index 1) := by
    let axis : Point size := (0,EuclideanSpace.single index 1)
    have minus : antipode axis = (-1 : ℝ) • axis := by simp [antipode_apply, axis]
    have eqn := entryEq axis
    rw [minus] at eqn
    simpa only [entry, ← Contact.proj_apply, hessian, Contact.tan_smul, map_smul,
      Contact.pair_smul_left, Contact.pair_smul_right, neg_one_mul, neg_neg] using eqn
  change length (grad field (antipode point)) * (0 - (entry (antipode point) (1,0) + ∑ i : Fin size,
    entry (antipode point) (0,EuclideanSpace.single i 1)) / _ - _ * _) =
    -(length (grad field point) * (0 - (entry point (1,0) + ∑ i : Fin size, entry point (0,EuclideanSpace.single i 1)) / _ - _ * _))
  simp only [lenEq, timeEq, angularEq, Finset.sum_neg_distrib, normEq, Prod.fst_neg]
  simp only [antipode_apply]
  ring

theorem trace_continuous_at {field : Point size → ℝ} {point : Point size}
    (smooth : ContDiffAt ℝ ∞ field point) (nonzero : length (grad field point) ≠ 0) (weight : ℝ) :
    ContinuousAt (parallelTrace (fun _ => weight) field) point := by
  have lengthReg := (Bochner.smoothLength (gradSmoothAt smooth) nonzero).continuousAt
  have normalReg := (Bochner.smoothNormal smooth nonzero).continuousAt
  have entryReg (vec : Point size) := (Bochner.smoothHessian smooth
    (Bochner.smoothProjection smooth nonzero (contDiffAt_const (c := vec)))
    (Bochner.smoothProjection smooth nonzero (contDiffAt_const (c := vec)))).continuousAt
  exact lengthReg.mul ((continuousAt_const.sub (((entryReg (1,0)).add
    (tendsto_finsetSum _ fun index _ => (entryReg (0,EuclideanSpace.single index 1)).tendsto)).div lengthReg nonzero)).sub
    (continuousAt_const.mul normalReg.fst))

end Cartan.CylinderAntipodalTrace

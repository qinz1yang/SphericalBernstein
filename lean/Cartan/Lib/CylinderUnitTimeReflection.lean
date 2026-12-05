import Cartan.Lib.CylinderSignedMeanTransport
import Cartan.Lib.CurveSecondDerivatives
import Cartan.Lib.AngularContactMetric

noncomputable section

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.CylinderUnitTimeReflection

open AngularCylinder

variable {size : ℕ}

def reversal : Point size →L[ℝ] Point size :=
  (-(ContinuousLinearMap.fst ℝ ℝ (Vector size))).prod (ContinuousLinearMap.snd ℝ ℝ (Vector size))

theorem reversal_apply (point : Point size) : reversal point = (-point.1, point.2) := rfl

private theorem reversal_twice (point : Point size) : reversal (reversal point) = point := by
  simp [reversal_apply]

private theorem pair_reverse (left right : Point size) :
    pairing (reversal left) (reversal right) = pairing left right := by simp [reversal_apply, pairing]

private theorem tangent_reverse (point vec : Point size) :
    tangent (reversal point) (reversal vec) = reversal (tangent point vec) := rfl

theorem tangent_derivatives_agree {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]
    {first second : Point size → space} {point vec : Point size}
    {firstJet secondJet : Point size →L[ℝ] space} (unit : ‖point.2‖ = 1)
    (tang : IsCylTangent point vec) (left : HasFDerivAt first firstJet point)
    (right : HasFDerivAt second secondJet point)
    (equal : ∀ᶠ pos in 𝓝 point, ‖pos.2‖ = 1 → first pos = second pos) : firstJet vec = secondJet vec := by
  let line := fun arg : ℝ => point.2 + arg • vec.2
  have base : line 0 = point.2 := by simp [line]
  have nonzero : line 0 ≠ 0 := norm_ne_zero_iff.mp (base ▸ unit ▸ one_ne_zero)
  have lineJet : HasDerivAt line vec.2 0 := by simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const vec.2).const_add point.2
  have normJet : HasDerivAt (fun arg => ‖line arg‖) 0 0 := by
    simpa [line, show ⟪point.2,vec.2⟫_ℝ = 0 from tang] using
      Calculus.hasDerivAt_norm_line' point.2 vec.2 0 nonzero
  let path := fun arg : ℝ => (point.1 + arg * vec.1, ‖line arg‖⁻¹ • line arg)
  have start : path 0 = point := by simp [path,base,unit]
  have jet : HasDerivAt path vec 0 := by
    have angular := (normJet.inv (norm_ne_zero_iff.mpr nonzero)).smul lineJet
    have clock := ((hasDerivAt_id (0 : ℝ)).mul_const vec.1).const_add point.1
    simpa [path,base,unit] using clock.prodMk angular
  have lim : Tendsto path (𝓝 0) (𝓝 point) := start ▸ jet.continuousAt
  have agree : first ∘ path =ᶠ[𝓝 0] second ∘ path := by
    filter_upwards [lim.eventually equal,lineJet.continuousAt.eventually_ne nonzero] with arg he hn
    exact he (norm_smul_inv_norm (𝕜 := ℝ) hn)
  exact (left.comp_hasDerivAt_of_eq 0 jet start.symm).unique
    ((right.comp_hasDerivAt_of_eq 0 jet start.symm).congr_of_eventuallyEq agree)

variable {region : Set (Point size)} {field : Point size → ℝ}

def EvenOnUnit (region : Set (Point size)) (field : Point size → ℝ) :=
  ∀ point ∈ region, ‖point.2‖ = 1 → reversal point ∈ region ∧ field (reversal point) = field point

theorem gradient_even (opened : IsOpen region) (smooth : ContDiffOn ℝ ∞ field region)
    (even : EvenOnUnit region field) {point : Point size} (inside : point ∈ region) (unit : ‖point.2‖ = 1) :
    grad field (reversal point) = reversal (grad field point) := by
  have target := (even point inside unit).1
  have left := ((smooth.contDiffAt (opened.mem_nhds target)).differentiableAt (by simp)).hasFDerivAt
  have right := ((smooth.contDiffAt (opened.mem_nhds inside)).differentiableAt (by simp)).hasFDerivAt
  have test (vec : Point size) (tang : IsCylTangent point vec) :
      pairing (grad field (reversal point)) (reversal vec) = pairing (grad field point) vec := by
    rw [dot_grad left.differentiableAt (show IsCylTangent (reversal point) (reversal vec) from tang),
      dot_grad right.differentiableAt tang]
    exact tangent_derivatives_agree unit tang (left.comp point reversal.hasFDerivAt) right
      ((show ∀ᶠ pos in 𝓝 point, pos ∈ region from opened.mem_nhds inside).mono fun pos mem hu => (even pos mem hu).2)
  let difference := grad field (reversal point) - reversal (grad field point)
  have tang : IsCylTangent point (reversal difference) :=
    (grad_mem (point := reversal point) unit field).sub (grad_mem unit field)
  have tested := test (reversal difference) tang
  rw [reversal_twice] at tested
  apply sub_eq_zero.mp
  apply eq_zero_of_dot_self
  change pairing difference difference = 0
  conv_lhs => lhs; change grad field (reversal point) - reversal (grad field point)
  rw [dot_sub_left, tested, ← pair_reverse (grad field point) (reversal difference), reversal_twice, sub_self]

theorem mean_even (opened : IsOpen region) (smooth : ContDiffOn ℝ ∞ field region)
    (even : EvenOnUnit region field) {point : Point size} (inside : point ∈ region) (unit : ‖point.2‖ = 1)
    (drift : ℝ → ℝ) (odd : drift (-point.1) = -drift point.1) :
    weightedMean drift field (reversal point) = weightedMean drift field point := by
  have target := (even point inside unit).1
  have first := ((gradSmoothAt (smooth.contDiffAt (opened.mem_nhds target))).differentiableAt (by simp)).hasFDerivAt
  have second := ((gradSmoothAt (smooth.contDiffAt (opened.mem_nhds inside))).differentiableAt (by simp)).hasFDerivAt
  have hess (left right : Point size) : hessian field (reversal point) (reversal left) (reversal right) =
      hessian field point left right := by
    have eqn := tangent_derivatives_agree unit (tangent_mem unit left) (first.comp point reversal.hasFDerivAt)
      (reversal.hasFDerivAt.comp point second) ((show ∀ᶠ pos in 𝓝 point, pos ∈ region from opened.mem_nhds inside).mono
        fun pos mem hu => gradient_even opened smooth even mem hu)
    change fderiv ℝ (grad field) (reversal point) (reversal (tangent point left)) =
      reversal (fderiv ℝ (grad field) point (tangent point left)) at eqn
    rw [hessian,hessian,tangent_reverse,tangent_reverse,eqn,pair_reverse]
  have gradEq := gradient_even opened smooth even inside unit
  have lengthEq : length (grad field (reversal point)) = length (grad field point) := by
    rw [gradEq,length,pair_reverse]; rfl
  have normal : unitNormal field (reversal point) = reversal (unitNormal field point) := by
    unfold unitNormal
    rw [lengthEq,gradEq,map_smul]
  have proj (vec : Point size) : levelProjection field (reversal point) (reversal vec) =
      reversal (levelProjection field point vec) := by simp only [levelProjection,normal,tangent_reverse,pair_reverse,map_sub,map_smul]
  let entry := fun pos vec => hessian field pos (levelProjection field pos vec) (levelProjection field pos vec)
  have moved (vec : Point size) : entry (reversal point) (reversal vec) = entry point vec := by simp only [entry,proj,hess]
  have timeEq : entry (reversal point) (1,0) = entry point (1,0) := by
    have negTime : reversal ((1,0) : Point size) = (-1 : ℝ) • ((1,0) : Point size) := by simp [reversal_apply]
    have test := moved ((1,0) : Point size)
    rw [negTime] at test
    simpa only [entry,← Contact.proj_apply,hessian,Contact.tan_smul,map_smul,
      Contact.pair_smul_left,Contact.pair_smul_right,neg_one_mul,neg_neg] using test
  have angular (index : Fin size) : entry (reversal point) (0,EuclideanSpace.single index 1) =
      entry point (0,EuclideanSpace.single index 1) := by simpa only [reversal_apply,neg_zero] using moved (0,EuclideanSpace.single index 1)
  change 0 - (entry (reversal point) (1,0) + ∑ index : Fin size, entry (reversal point) (0,EuclideanSpace.single index 1)) /
    length (grad field (reversal point)) - drift (-point.1) * (unitNormal field (reversal point)).1 =
    0 - (entry point (1,0) + ∑ index : Fin size, entry point (0,EuclideanSpace.single index 1)) / _ - _
  simp only [timeEq,angular,lengthEq,odd,normal]
  rw [reversal_apply,neg_mul_neg]

end Cartan.CylinderUnitTimeReflection

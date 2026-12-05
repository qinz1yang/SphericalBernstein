import Cartan.Lib.PhysicalJetWeakEquation
import Cartan.Lib.ScalarElliptic.Moser.Holder.PublicEstimate

noncomputable section

open MeasureTheory Metric Filter Set InnerProductSpace
open scoped ContDiff Topology ENNReal

namespace Cartan.DivergenceJets

variable {dim : ℕ} {domain : Set (Space dim)}

def actionMatrix (operator : Space dim →L[ℝ] Space dim) : Matrix (Fin dim) (Fin dim) ℝ :=
  fun row column => operator (axis column) row

theorem actionMatrix_apply (operator : Space dim →L[ℝ] Space dim) (vector : Space dim) :
    DeGiorgi.matMulE (actionMatrix operator) vector = operator vector := by
  ext index
  change (∑ column, operator (axis column) index * vector column) = operator vector index
  simpa only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, mul_comm]
    using (eval_eq_sum_axis ((EuclideanSpace.proj index (𝕜 := ℝ)).comp operator) vector).symm

theorem inverse_actionMatrix_coercive {operator : Space dim →L[ℝ] Space dim} {cap : ℝ}
    (capPos : 0 < cap) (coercive : ∀ vector, ‖vector‖ ^ 2 ≤ inner ℝ vector (operator vector))
    (bounded : ∀ vector, ‖operator vector‖ ≤ cap * ‖vector‖) (vector : Space dim) :
    (cap ^ 2)⁻¹ * ‖vector‖ ^ 2 ≤ inner ℝ vector (DeGiorgi.matMulE (actionMatrix operator)⁻¹ vector) := by
  classical
  have nonsingular : IsUnit (actionMatrix operator).det := by
    rw [isUnit_iff_ne_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨coord, nonzero, killed⟩
    let test : Space dim := WithLp.toLp 2 coord
    have killed' : operator test = 0 := by
      rw [← actionMatrix_apply]
      exact congrArg (WithLp.toLp 2) killed
    have sq := coercive test
    rw [killed', inner_zero_right] at sq
    have zero : test = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg test])
    exact nonzero (congrArg WithLp.ofLp zero)
  let preimage := DeGiorgi.matMulE (actionMatrix operator)⁻¹ vector
  have evaluate : operator preimage = vector := by
    rw [← actionMatrix_apply]
    apply PiLp.ext
    intro index
    simp [preimage, DeGiorgi.matMulE, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ nonsingular]
  have normBound := bounded preimage
  rw [evaluate] at normBound
  have sqBound := pow_le_pow_left₀ (norm_nonneg _) normBound 2
  rw [mul_pow] at sqBound
  change _ ≤ inner ℝ vector preimage
  calc
    _ ≤ ‖preimage‖ ^ 2 := (inv_mul_le_iff₀ (sq_pos_of_pos capPos)).2 sqBound
    _ ≤ inner ℝ preimage (operator preimage) := coercive preimage
    _ = inner ℝ vector preimage := by rw [evaluate, real_inner_comm]

theorem exists_normalizedCoeff [NeZero dim] (openDomain : IsOpen domain)
    {operator : Space dim → Space dim →L[ℝ] Space dim} {cap : ℝ} (oneLe : 1 ≤ cap)
    (cont : ∀ row column, ContinuousOn (fun pos => operator pos (axis column) row) domain)
    (coercive : ∀ pos ∈ domain, ∀ vector, ‖vector‖ ^ 2 ≤ inner ℝ vector (operator pos vector))
    (bounded : ∀ pos ∈ domain, ∀ vector, ‖operator pos vector‖ ≤ cap * ‖vector‖) :
    ∃ coeff : DeGiorgi.NormalizedEllipticCoeff dim domain, coeff.1.Λ = cap ^ 2 ∧
      ∀ pos ∈ domain, ∀ vector, DeGiorgi.matMulE (coeff.1.a pos) vector = operator pos vector := by
  classical
  let matrix : Space dim → Matrix (Fin dim) (Fin dim) ℝ :=
    domain.piecewise (fun pos => actionMatrix (operator pos)) 0
  have matrixOn {pos} (member : pos ∈ domain) : matrix pos = actionMatrix (operator pos) :=
    piecewise_eq_of_mem _ _ _ member
  let coeff : DeGiorgi.EllipticCoeff dim domain := {
    a := matrix
    lam := 1
    Λ := cap ^ 2
    measurable_comp := by
      intro row column
      have measurable := (cont row column).measurable_piecewise
        (continuousOn_const (c := (0 : ℝ))) openDomain.measurableSet
      convert measurable using 1
      ext pos
      by_cases member : pos ∈ domain <;> simp [matrix, actionMatrix, Set.piecewise, member]
    hlam := zero_lt_one
    hΛ := one_le_pow₀ oneLe
    coercive := by
      filter_upwards [ae_restrict_mem openDomain.measurableSet] with pos member
      simpa only [one_mul, matrixOn member, actionMatrix_apply] using coercive pos member
    coercive_inv := by
      filter_upwards [ae_restrict_mem openDomain.measurableSet] with pos member
      simpa only [matrixOn member] using inverse_actionMatrix_coercive (zero_lt_one.trans_le oneLe)
        (coercive pos member) (bounded pos member) }
  refine ⟨⟨coeff, rfl⟩, rfl, fun pos member vector => ?_⟩
  change DeGiorgi.matMulE (matrix pos) vector = operator pos vector
  rw [matrixOn member, actionMatrix_apply]

theorem gradient_coordinate (graph : Space dim → ℝ) (pos : Space dim) (index : Fin dim) :
    gradient graph pos index = fderiv ℝ graph pos (axis index) := by
  rw [← inner_gradient_left (f := graph), axis, EuclideanSpace.inner_single_right]
  simp

theorem memLp_on_ball_of_continuousOn_closedBall {center : Space dim} {radius : ℝ}
    {value : Space dim → ℝ} (reg : ContinuousOn value (closedBall center radius)) :
    MemLp value 2 (volume.restrict (ball center radius)) := by
  have : IsFiniteMeasure (volume.restrict (ball center radius)) :=
    ⟨by simpa using measure_ball_lt_top (μ := volume)⟩
  obtain ⟨bound, uniform⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn reg
  refine MemLp.of_bound ((reg.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) bound ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := center) (ε := radius))] with pos member
  exact uniform pos (ball_subset_closedBall member)

def classicalBallWitness [NeZero dim] {center : Space dim} {radius : ℝ} {graph : Space dim → ℝ}
    (reg : ∀ pos ∈ closedBall center radius, ContDiffAt ℝ 1 graph pos) :
    DeGiorgi.MemW1pWitness 2 graph (ball center radius) where
  memLp := memLp_on_ball_of_continuousOn_closedBall (fun pos member => (reg pos member).continuousAt.continuousWithinAt)
  weakGrad := gradient graph
  weakGrad_component_memLp := by
    intro index
    apply memLp_on_ball_of_continuousOn_closedBall
    simp_rw [gradient_coordinate]
    intro pos member
    exact (((reg pos member).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  isWeakGrad := by
    intro index test testReg compact inside
    simp_rw [gradient_coordinate]
    exact integralByPartsOn isOpen_ball (fun pos member =>
      (reg pos (ball_subset_closedBall member)).contDiffWithinAt) (testReg.of_le (by simp)) compact inside _

theorem classical_isHomogeneousWeakSolution [NeZero dim] {center : Space dim} {radius : ℝ}
    (coeff : DeGiorgi.EllipticCoeff dim (ball center radius)) {graph : Space dim → ℝ}
    {field : Space dim → Space dim} (reg : ∀ pos ∈ closedBall center radius, ContDiffAt ℝ 1 graph pos)
    (fieldReg : ContDiffOn ℝ 1 field (ball center radius))
    (coeffAction : ∀ pos ∈ ball center radius,
      DeGiorgi.matMulE (coeff.a pos) (gradient graph pos) = field pos)
    (equation : ∀ pos ∈ ball center radius, fieldDivergence field pos = 0) :
    DeGiorgi.IsHomogeneousWeakSolution coeff graph := by
  let witness := classicalBallWitness reg
  refine ⟨witness.memW1p, ?_⟩
  apply DeGiorgi.bilinFormOfCoeff_eq_of_isSmoothTestOn isOpen_ball coeff (fun _ => 0)
    (by intros; simp) (by intros; simp) 0 (by intros; simp) witness
  intro test goodTest
  have same (pos : Space dim) : DeGiorgi.smoothGradField test pos = gradient test pos := by
    ext index
    exact (gradient_coordinate test pos index).symm
  change (∫ pos in ball center radius,
    inner ℝ (DeGiorgi.matMulE (coeff.a pos) (gradient graph pos)) (DeGiorgi.smoothGradField test pos)) = 0
  calc
    _ = ∫ pos in ball center radius, fderiv ℝ test pos (field pos) := by
      apply setIntegral_congr_fun measurableSet_ball
      intro pos member
      change inner ℝ (DeGiorgi.matMulE (coeff.a pos) (gradient graph pos))
        (DeGiorgi.smoothGradField test pos) = fderiv ℝ test pos (field pos)
      rw [coeffAction pos member, same, real_inner_comm, inner_gradient_left]
    _ = -∫ pos in ball center radius, fieldDivergence field pos * test pos :=
      fieldDivergence_weak isOpen_ball fieldReg (goodTest.1.of_le (by simp)) goodTest.2.1 goodTest.2.2
    _ = 0 := by
      rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_ball
        (fun pos member => by simp [equation pos member])]
      simp

end Cartan.DivergenceJets

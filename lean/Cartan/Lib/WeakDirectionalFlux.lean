import Cartan.Lib.ClassicalDivergenceMoser

noncomputable section

open MeasureTheory Metric Set InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.WeakDirectionalFlux

open DivergenceJets

variable {dim : ℕ} {domain : Set (Space dim)}

theorem test_compensated_flux {field : Space dim → Space dim} {test : Space dim → ℝ}
    (openDomain : IsOpen domain) (fieldReg : ContDiffOn ℝ 1 field domain)
    (testReg : ContDiff ℝ ∞ test) (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain)
    (offset direction : Space dim) :
    (∫ pos in domain, fderiv ℝ test pos (offset + (fderiv ℝ field pos direction -
      fieldDivergence field pos • direction))) = 0 := by
  let testDir := fun (vec pos : Space dim) => fderiv ℝ test pos vec
  have partialReg (vec) : ContDiff ℝ 1 (testDir vec) :=
    (testReg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have partialSupport (vec) : tsupport (testDir vec) ⊆ domain :=
    (tsupport_fderiv_apply_subset ℝ vec).trans inside
  have partialCompact (vec) : HasCompactSupport (testDir vec) := compact.fderiv_apply (𝕜 := ℝ) vec
  have symmetry (pos left right : Space dim) :
      fderiv ℝ (testDir right) pos left = fderiv ℝ (testDir left) pos right := by
    have differentiable := (testReg.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero pos
    have deriv (vec : Space dim) : fderiv ℝ (testDir vec) pos = _ :=
      ((ContinuousLinearMap.apply ℝ ℝ vec).hasFDerivAt.comp pos differentiable.hasFDerivAt).fderiv
    rw [deriv, deriv]
    exact (testReg.contDiffAt.isSymmSndFDerivAt (by simp)).eq left right
  let coord := fun (index : Fin dim) (pos : Space dim) => field pos index
  have coordReg (index) : ContDiffOn ℝ 1 (coord index) domain :=
    (EuclideanSpace.proj index (𝕜 := ℝ)).contDiff.comp_contDiffOn fieldReg
  have coordEq (index) (vec : Space dim) (pos) (member : pos ∈ domain) :
      fderiv ℝ (coord index) pos vec = (fderiv ℝ field pos vec) index :=
    congrArg (fun form : Space dim →L[ℝ] ℝ => form vec)
      (((EuclideanSpace.proj index (𝕜 := ℝ)).hasFDerivAt.comp pos
        ((fieldReg.contDiffAt (openDomain.mem_nhds member)).differentiableAt one_ne_zero).hasFDerivAt).fderiv)
  let term := fun (index : Fin dim) (left right pos : Space dim) =>
    fderiv ℝ (coord index) pos left * testDir right pos
  have termInt (index left right) : IntegrableOn (term index left right) domain := by
    apply Integrable.integrableOn
    apply integrable_mul_local_test _ (partialReg right).continuous (partialCompact right) (partialSupport right)
    intro pos member
    exact ((((coordReg index).contDiffAt (openDomain.mem_nhds member)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have swap (index left right) :
      (∫ pos in domain, term index left right pos) = ∫ pos in domain, term index right left pos := by
    have first := integralByPartsOn openDomain (coordReg index) (partialReg right)
      (partialCompact right) (partialSupport right) left
    have second := integralByPartsOn openDomain (coordReg index) (partialReg left)
      (partialCompact left) (partialSupport left) right
    simp only [symmetry (left := left) (right := right)] at first
    exact neg_injective (first.symm.trans second)
  have offInt : IntegrableOn (testDir offset) domain :=
    ((partialReg offset).continuous.integrable_of_hasCompactSupport (partialCompact offset)).integrableOn
  have offZero : (∫ pos in domain, testDir offset pos) = 0 := by
    simpa [testDir] using integralByPartsOn (coeff := fun _ => (1 : ℝ)) openDomain contDiffOn_const
      (testReg.of_le (by simp)) compact inside offset
  have intSub (index : Fin dim) : IntegrableOn (fun pos => term index direction (axis index) pos -
      term index (axis index) direction pos) domain :=
    (termInt index direction (axis index)).sub (termInt index (axis index) direction)
  calc
    _ = ∫ pos in domain, testDir offset pos + ∑ index,
        (term index direction (axis index) pos - term index (axis index) direction pos) := by
      apply setIntegral_congr_fun openDomain.measurableSet
      intro pos member
      simp only [map_add, map_sub, map_smul, smul_eq_mul, Finset.sum_sub_distrib,
        fieldDivergence, Finset.sum_mul, term, testDir, coordEq _ _ _ member]
      rw [eval_eq_sum_axis (fderiv ℝ test pos) (fderiv ℝ field pos direction)]
    _ = 0 := by
      rw [integral_add offInt (integrable_finsetSum Finset.univ (fun index _ => intSub index)),
        offZero, zero_add, integral_finsetSum Finset.univ (fun index _ => intSub index)]
      apply Finset.sum_eq_zero
      intro index _
      rw [integral_sub (termInt index direction (axis index)) (termInt index (axis index) direction),
        swap index direction (axis index), sub_self]

theorem homogeneous_of_compensated_flux [NeZero dim] {center : Space dim} {radius : ℝ}
    (coeff : DeGiorgi.EllipticCoeff dim (ball center radius)) {value : Space dim → ℝ}
    (reg : ∀ pos ∈ closedBall center radius, ContDiffAt ℝ 1 value pos)
    (field : Space dim → Space dim) (fieldReg : ContDiffOn ℝ 1 field (ball center radius))
    (offset direction : Space dim)
    (action : ∀ pos ∈ ball center radius, DeGiorgi.matMulE (coeff.a pos) (gradient value pos) =
      offset + (fderiv ℝ field pos direction - fieldDivergence field pos • direction)) :
    DeGiorgi.IsHomogeneousWeakSolution coeff value := by
  let witness := classicalBallWitness reg
  refine ⟨witness.memW1p, ?_⟩
  apply DeGiorgi.bilinFormOfCoeff_eq_of_isSmoothTestOn isOpen_ball coeff (fun _ => 0)
    (by intros; simp) (by intros; simp) 0 (by intros; simp) witness
  intro test goodTest
  have same (pos : Space dim) : DeGiorgi.smoothGradField test pos = gradient test pos := by
    ext index
    exact (gradient_coordinate test pos index).symm
  change (∫ pos in ball center radius, inner ℝ (DeGiorgi.matMulE (coeff.a pos) (gradient value pos))
    (DeGiorgi.smoothGradField test pos)) = 0
  refine (setIntegral_congr_fun measurableSet_ball ?_).trans
    (test_compensated_flux isOpen_ball fieldReg goodTest.1 goodTest.2.1 goodTest.2.2 offset direction)
  intro pos member
  dsimp only
  rw [action pos member, same, real_inner_comm, inner_gradient_left]

end Cartan.WeakDirectionalFlux

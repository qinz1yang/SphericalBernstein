import Cartan.Lib.FoldedSlabDistanceFrame
import Cartan.Lib.FoldedZeroRayCalculus
import Cartan.Lib.FoldedHessianStretchJets

noncomputable section

namespace Cartan.FoldedCoreSlabTraceForm

open FoldedChamberHessianFiber FoldedSlabDistanceFrame FoldedContactBlockBudget

theorem acceleration_of_trace {fiber : Fiber} (budget : fiber.WithinBudget) {acceleration drift : ℝ}
    (driftBound : |drift| ≤ 22)
    (trace : |(∑ index, fiber.curv index) - acceleration / (1 + fiber.speed ^ 2) + drift * fiber.speed| ≤ 1 / 2 ^ 30) :
    |acceleration| ≤ 48 := by
  have ratio : 1 + fiber.speed ^ 2 ≤ (1301 / 1000 : ℝ) ^ 2 := by
    have sq := (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mpr budget.2.1
    rwa [Real.sq_sqrt (by positivity)] at sq
  have speed : |fiber.speed| ≤ 833 / 1000 := abs_le_of_sq_le_sq (by linarith only [ratio]) (by norm_num)
  have shape : |∑ index, fiber.curv index| ≤ 10002 / 1000 := by
    have sq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 4 => (1 : ℝ)) fiber.curv
    norm_num only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one] at sq
    exact abs_le_of_sq_le_sq (by linarith only [sq, budget.1]) (by norm_num)
  have driftTerm : |drift * fiber.speed| ≤ 22 * (833 / 1000) := by
    rw [abs_mul]; exact mul_le_mul driftBound speed (abs_nonneg _) (by norm_num)
  have scaled : |acceleration / (1 + fiber.speed ^ 2)| ≤ 10002 / 1000 + 22 * (833 / 1000) + 1 / 2 ^ 30 := by
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp shape).1, (abs_le.mp shape).2,
      (abs_le.mp driftTerm).1, (abs_le.mp driftTerm).2, (abs_le.mp trace).1, (abs_le.mp trace).2]
  have pos : 0 < 1 + fiber.speed ^ 2 := by positivity
  rw [abs_div, abs_of_pos pos] at scaled
  exact ((div_le_iff₀ pos).mp scaled).trans ((mul_le_mul_of_nonneg_left ratio (by norm_num)).trans (by norm_num))

theorem form_of_acceleration {fiber : Fiber} (budget : fiber.WithinBudget) {acceleration angle : ℝ}
    (timeBound : |acceleration| ≤ 48) (gate : |angle| ≤ 1 / 2 ^ 23) : parallelFormBound fiber acceleration angle 51 := by
  let stretch := fun index => Real.cos angle - fiber.curv index * Real.sin angle
  have lower (index : Fin 4) : (999 / 1000 : ℝ) ≤ stretch index :=
    (by norm_num [minStretch, heightGate] : (999 / 1000 : ℝ) ≤ minStretch (5001 / 1000)).trans
      (stretch_bounds gate (FoldedHessianStretchJets.curvature_bound budget index)).1
  have positive (index : Fin 4) : 0 < stretch index := lt_of_lt_of_le (by norm_num) (lower index)
  have gradient : |fiber.gradient / stretch 0| ≤ 201 / 100 := by
    rw [abs_div, abs_of_pos (positive 0), div_le_iff₀ (positive 0)]
    linarith only [budget.2.2, lower 0]
  have shift : |Real.sin angle / stretch 0 * fiber.gradient ^ 2| ≤ 1 / 100 := by
    have sine : |Real.sin angle| ≤ 1 / 2 ^ 23 := Real.abs_sin_le_abs.trans gate
    have sq := sq_le_sq' (abs_le.mp budget.2.2).1 (abs_le.mp budget.2.2).2
    rw [abs_mul, abs_of_nonneg (sq_nonneg fiber.gradient), abs_div, abs_of_pos (positive 0)]
    have frac : |Real.sin angle| / stretch 0 ≤ 1 / 1000000 := (div_le_iff₀ (positive 0)).mpr
      (by linarith only [sine, lower 0])
    exact (mul_le_mul frac sq (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have bent (index : Fin 4) : |(Real.sin angle + fiber.curv index * Real.cos angle) / stretch index| ≤ 6 := by
    rw [abs_div, abs_of_pos (positive index), div_le_iff₀ (positive index)]
    have prod : |fiber.curv index * Real.cos angle| ≤ 5001 / 1000 := by
      rw [abs_mul]; exact (mul_le_mul (FoldedHessianStretchJets.curvature_bound budget index)
        (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
    linarith only [abs_add_le (Real.sin angle) (fiber.curv index * Real.cos angle),
      Real.abs_sin_le_abs.trans gate, prod, lower index]
  intro time angular
  have diag : |(acceleration - Real.sin angle / stretch 0 * fiber.gradient ^ 2) * time ^ 2| ≤
      (48 + 1 / 100) * time ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg time)]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add timeBound shift)) (sq_nonneg _)
  have crossTerm : |2 * (fiber.gradient / stretch 0) * time * angular 0| ≤ (201 / 100) * (time ^ 2 + angular 0 ^ 2) := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have young := sq_nonneg (|time| - |angular 0|)
    have coeff := mul_le_mul_of_nonneg_right gradient (mul_nonneg (abs_nonneg time) (abs_nonneg (angular 0)))
    nlinarith only [young, coeff, sq_abs time, sq_abs (angular 0)]
  let term := fun index => (Real.sin angle + fiber.curv index * Real.cos angle) / stretch index * angular index ^ 2
  have terms : |∑ index, term index| ≤ 6 * ∑ index, angular index ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun index _ => ?_
    dsimp only [term]; rw [abs_mul, abs_of_nonneg (sq_nonneg (angular index))]
    exact mul_le_mul_of_nonneg_right (bent index) (sq_nonneg _)
  have first := Finset.single_le_sum (fun (index : Fin 4) (_ : index ∈ Finset.univ) => sq_nonneg (angular index))
    (Finset.mem_univ (0 : Fin 4))
  change |(acceleration - Real.sin angle / stretch 0 * fiber.gradient ^ 2) * time ^ 2 -
      2 * (fiber.gradient / stretch 0) * time * angular 0 - ∑ index, term index| ≤ _
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add diag crossTerm)) terms).trans
    (by linarith only [first, sq_nonneg time, sq_nonneg (angular 0)]))

theorem form_of_traceJet {points : Field (Vec 3)} {param logq label angle : ℝ}
    (budget : (dataAt points param logq label).WithinBudget) (gate : |angle| ≤ 1 / 2 ^ 23)
    (drift : |AngularCylinder.radialDrift param (FoldedCoreSlab.timeAt param logq)| ≤ 22)
    (trace : |FoldedZeroRayCalculus.traceJet points param logq label| ≤ 1 / 2 ^ 30) :
    parallelFormBound (dataAt points param logq label) (timeEntry points param logq label) angle 51 := by
  apply form_of_acceleration budget _ gate
  apply acceleration_of_trace budget drift
  unfold FoldedZeroRayCalculus.traceJet at trace
  dsimp only [timeEntry, dataAt]
  convert trace using 2
  ring

end Cartan.FoldedCoreSlabTraceForm

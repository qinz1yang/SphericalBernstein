import Cartan.Spec.angular_quadratic_contact_trace_bound
import Cartan.Lib.AngularContactProjectionTrace
import Cartan.Lib.AngularContactNormalBounds
import Cartan.Lib.AngularStripQuadraticJets

noncomputable section

namespace Cartan.Proof

open Cartan.AngularCylinder Cartan.AngularCylinder.Contact

private theorem quadratic_operator {size : ℕ} (graph : LevelGraph size) (x : Point size)
    (drift : ℝ → ℝ) (c sign t : ℝ) (hx : x ∈ graph.carrier)
    (hn : pairing (unitNormal graph.defining x) (unitNormal graph.defining x) = 1) :
    levelDriftOperator drift graph.defining (stripQuadraticTest graph.distance c sign t) x =
      sign * (projectedTrace x graph.defining (hessForm graph.distance x) +
        weightedMean drift graph.defining x * pairing (grad graph.distance x) (unitNormal graph.defining x) +
        drift x.1 * (grad graph.distance x).1) +
      (2*t*(x.1-c)) * (weightedMean drift graph.defining x * (unitNormal graph.defining x).1 + drift x.1) +
      2*t*‖(unitNormal graph.defining x).2‖^2 := by
  let v := fun i => levelProjection graph.defining x (frameAxis i)
  let test := stripQuadraticTest graph.distance c sign t
  have hsum : (∑ i, hessian test x (v i) (v i)) =
      sign * projectedTrace x graph.defining (hessForm graph.distance x) + 2*t*‖(unitNormal graph.defining x).2‖^2 := calc
    _ = ∑ i, (sign * hessian graph.distance x (v i) (v i) + (2*t)*(v i).1^2) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [test]
      rw [quadratic_hessian hx.1]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, time_trace x graph.defining hx.2.1 hn]
      rfl
  have hop : levelDriftOperator drift graph.defining test x = (∑ i, hessian test x (v i) (v i)) +
      weightedMean drift graph.defining x * pairing (grad test x) (unitNormal graph.defining x) +
      drift x.1 * (grad test x).1 := by rw [Fintype.sum_option]; rfl
  rw [hop, hsum]
  dsimp only [test]
  rw [quadratic_grad ((graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds hx.1)).differentiableAt
    (by simp))]
  simp only [pair_add_left, pair_smul_left, pair_time, Prod.fst_add, Prod.smul_fst, smul_eq_mul, timeAxis,
    mul_one]
  ring

theorem angular_quadratic_contact_trace_bound : Cartan.Spec.angular_quadratic_contact_trace_bound := by
  intro size _ graph x drift speed K force c width sign t hx hpos hslope hspeed hB hmean hdrift
    hM hK hf hw hsign ht hc hD
  let A := grad graph.distance x
  let n := unitNormal graph.defining x
  let m := unitNormal graph.distance x
  let P := length (levelProjection graph.defining x A)
  let H := weightedMean drift graph.defining x
  let B := hessForm graph.distance x
  let T := projectedTrace x graph.defining B
  let S := projectedTrace x graph.distance B
  let par := parallelTrace drift graph.distance x
  let r := 2*t*(x.1-c)
  have hunit := graph.angular_unit x hx.1 hx.2.1
  have hQ : 1 ≤ length A := hunit ▸ snd_le_len A
  have hg : length (grad graph.defining x) ≠ 0 := by
    intro hz
    have hzero : unitNormal graph.defining x = 0 := by simp [unitNormal,hz]
    change 0 < pairing A (unitNormal graph.defining x) at hpos
    simpa [hzero,pairing] using hpos
  have hn : pairing n n = 1 := pair_normal x _ hg
  have hm : pairing m m = 1 := pair_normal x _ (by change length A ≠ 0; linarith)
  have hres : P = length (A - pairing A n • n) := by
    dsimp only [P, levelProjection]
    rw [show tangent x A = A from tan_grad x hx.2.1 _]
  have ht' : (15/16:ℝ)^2/speed^2 ≤ ‖n.2‖^2 :=
    time_lower A n hn hunit speed hM hspeed (hres ▸ hslope)
  rw [quadratic_grad ((graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds hx.1)).differentiableAt
    (by simp))] at hc
  have hr : |r| ≤ 2*t*width := by
    dsimp only [r]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*t)]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  have hP : P ≤ 2*t*width := (contact_slope x A graph.defining sign r hsign hn hc).trans hr
  have hdiff : |T - S| ≤ 2*K*P := by
    have heq : T - S = B m m - B n n := by
      dsimp only [T,S]
      rw [projectedTrace_eq x graph.defining B hx.2.1 hn, projectedTrace_eq x graph.distance B hx.2.1 hm]
      change _ - B n n - (_ - B m m) = _
      ring
    rw [heq, abs_sub_comm, hres]
    exact distance_normal_difference B K hK hB A n hn hQ
  have hpar : par = -S - drift x.1 * A.1 := parallel_trace_eq x graph.distance drift
    (by change length A ≠ 0; linarith)
  have hforce : |H * pairing A n| ≤ speed*force := by
    rw [abs_mul, mul_comm speed force]
    exact mul_le_mul hmean ((pair_unit_le A n hn).trans hspeed) (abs_nonneg _) hf.1
  have hfield : |T + H * pairing A n + drift x.1 * A.1| ≤ 2*K*P + |par| + speed*force := calc
    _ = |((T-S) + -par) + H*pairing A n| := by congr 1; linarith only [hpar]
    _ ≤ |(T-S) + -par| + |H*pairing A n| := abs_add_le _ _
    _ ≤ (|T-S| + |-par|) + |H*pairing A n| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by rw [abs_neg]; exact add_le_add (add_le_add hdiff le_rfl) hforce
  have hnt : |n.1| ≤ 1 := by
    simpa [length, pairing, timeAxis] using pair_unit_le (timeAxis size) n hn
  have htime : |H*n.1 + drift x.1| ≤ 23 := calc
    _ ≤ |H*n.1| + |drift x.1| := abs_add_le _ _
    _ ≤ 1*1 + 22 := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul (hmean.trans hf.2) hnt (abs_nonneg _) zero_le_one) hdrift
    _ = _ := by norm_num
  have h₁ : |sign * (T + H * pairing A n + drift x.1 * A.1)| ≤ 2*K*P + |par| + speed*force := by
    rwa [abs_mul, hsign, one_mul]
  have h₂ : |r * (H*n.1 + drift x.1)| ≤ 2*t*width*23 := by
    rw [abs_mul]
    exact mul_le_mul hr htime (abs_nonneg _) (hr.trans' (abs_nonneg _))
  rw [quadratic_operator graph x drift c sign t hx hn] at hD
  change sign*(T + H*pairing A n + drift x.1*A.1) + r*(H*n.1 + drift x.1) + 2*t*‖n.2‖^2 ≤ 0 at hD
  change 2*((15/16:ℝ)^2/speed^2 - (23+2*K)*width)*t ≤ |par| + speed*force
  linarith only [hD, (abs_le.mp h₁).1, (abs_le.mp h₂).1,
    mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2*t),
    mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 2*K)]

end Cartan.Proof

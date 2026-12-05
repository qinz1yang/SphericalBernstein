import Cartan.Lib.WeakTraceLiftMass
import Cartan.Lib.WeakTracePotentialLift

noncomputable section

open Cartan.DivergenceJets Cartan.DivergenceJets.Interior Cartan.DivergenceJets.Lift
open Cartan.WeakTracePotentialLift Cartan.WeakTraceLiftMass
open MeasureTheory Metric
open scoped ContDiff Topology

namespace Cartan.WeakTraceLiftControl

variable {dim other : ℕ} {Index Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  {site : Index → Space dim} {alpha : ℝ}

theorem pull {site' : Index → Space other} {field : Index → Space dim → Target}
    (control : Bounded site alpha field) (map : Space other →L[ℝ] Space dim)
    (centers : ∀ idx, map (site' idx) = site idx) (contraction : ∀ vec, ‖map vec‖ ≤ ‖vec‖)
    (positive : 0 ≤ alpha) : Bounded site' alpha (fun idx point => field idx (map point)) := by
  obtain ⟨radius, radPos, cap, nonneg, onBall⟩ := control
  have inside {idx : Index} {point} (mem : point ∈ ball (site' idx) radius) : map point ∈ ball (site idx) radius := by
    rw [mem_ball, dist_eq_norm, ← centers idx, ← map_sub]
    exact (contraction _).trans_lt mem
  refine ⟨radius, radPos, cap, nonneg,
    fun idx point mem => (onBall.smooth idx _ (inside mem)).comp point map.contDiff.contDiffAt,
    fun idx point mem => onBall.bounded idx _ (inside mem), ?_⟩
  intro idx point mem loc hm
  refine (onBall.holder idx _ (inside mem) _ (inside hm)).trans (mul_le_mul_of_nonneg_left ?_ nonneg)
  rw [← map_sub]; exact Real.rpow_le_rpow (norm_nonneg _) (contraction _) positive

theorem pull_tail {field : Index → Space dim → Target} (control : Bounded site alpha field)
    (positive : 0 ≤ alpha) : Bounded (fun idx => Lift.insert (site idx)) alpha
      (fun idx point => field idx (tail point)) := pull control tail (fun _ => tail_insert _) tail_norm_le positive

private theorem multiply {first second : Index → Space dim → ℝ} (left : Bounded site alpha first)
    (right : Bounded site alpha second) : Bounded site alpha (fun idx point => first idx point * second idx point) :=
  left.bilinear right (ContinuousLinearMap.mul ℝ ℝ)

private theorem vertical_bound (site : Index → Space dim) (positive : 0 < alpha) (small : alpha ≤ 1) :
    Bounded (fun idx => Lift.insert (site idx)) alpha (fun _ point => point 0) := by
  let cap := max 1 ‖head (dim := dim)‖
  apply Bounded.of_derivative_bound positive small (cap := cap) ((norm_nonneg (head (dim := dim))).trans (le_max_right 1 _))
  refine ⟨1, zero_lt_one, fun idx point mem => ⟨head.contDiff.contDiffAt, (vertical_lt mem).le.trans (le_max_left ..), ?_⟩⟩
  change ‖fderiv ℝ head point‖ ≤ _
  rw [head.fderiv]; exact le_max_right ..

private theorem const_bound (site : Index → Space dim) (num : ℝ) :
    Bounded site alpha (fun _ _ => num) := (Jets.const (exponent := alpha) (site := site) 0 num).base

private theorem block_bound {weights : Index → Space dim → ℝ} {ops : Index → Space dim → Operator other}
    (weightsBound : Bounded site alpha weights) (opsBound : Bounded site alpha ops) :
    Bounded site alpha (fun idx point => block (weights idx point) (ops idx point)) :=
  (weightsBound.linear ((ContinuousLinearMap.id ℝ ℝ).smulRight (head.smulRight (axis 0) : Operator (other+1)))).add
    (opsBound.linear horizontalMap)

theorem total_bounded (positive : 0 < alpha) (small : alpha ≤ 1) (base : ℝ)
    {op : Index → Space dim → Operator dim} {potential load : Index → Space dim → ℝ}
    (opBound : Bounded site alpha op) (potBound : Bounded site alpha potential) (loadBound : Bounded site alpha load) :
    Bounded (fun idx => Lift.insert (Lift.insert (site idx))) alpha
      (fun idx => totalOp base (op idx) (potential idx) (load idx)) := by
  let site₁ := fun idx => Lift.insert (site idx)
  let site₂ := fun idx => Lift.insert (site₁ idx)
  have head₁ := vertical_bound site positive small
  have head₂ := vertical_bound site₁ positive small
  have fac : Bounded site₁ alpha (fun _ => factor) := (const_bound site₁ 1).add head₁
  have prim : Bounded site₁ alpha (fun _ => primitive) := by
    apply (head₁.add (multiply (multiply head₁ head₁) (const_bound site₁ (2 : ℝ)⁻¹))).congr (Near.all _)
    intro idx point; simp [primitive, pow_two]
  have first : Bounded site₁ alpha (fun idx => firstOp base (op idx) (potential idx)) :=
    block_bound (Jets.sub (order := 0) (const_bound site₁ base) (multiply prim (pull_tail potBound positive.le))) (pull_tail opBound positive.le)
  exact block_bound ((const_bound site₂ base).add (multiply (multiply head₂ (pull_tail fac positive.le))
      (pull_tail (pull_tail loadBound positive.le) positive.le))) (pull_tail first positive.le)

theorem total_coercive {center : Space dim} {radius lower cap : ℝ} (small : radius ≤ 1)
    {op : Space dim → Operator dim} {potential load : Space dim → ℝ}
    {point : Space ((dim+1)+1)} (mem : point ∈ ball (Lift.insert (Lift.insert center)) radius)
    (elliptic : ∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ (op (tail (tail point)) vec) vec)
    (potBound : |potential (tail (tail point))| ≤ cap) (loadBound : |load (tail (tail point))| ≤ cap) :
    ∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ (totalOp (lower + 2 * cap) op potential load point vec) vec := by
  have firstSmall := (vertical_lt (tail_mem mem)).le.trans small
  have secondSmall := (vertical_lt mem).le.trans small
  have facBound : |factor (tail point)| ≤ 2 := by
    unfold factor
    refine (abs_add_le ..).trans ?_
    rw [abs_one]; linarith
  have primBound : |primitive (tail point)| ≤ 2 := by
    unfold primitive
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ((tail point) 0)), abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    have sqLe := pow_le_pow_left₀ (abs_nonneg _) firstSmall 2
    rw [sq_abs, one_pow] at sqLe
    linarith
  apply block_coercive
  · have large : |point 0 * factor (tail point) * load (tail (tail point))| ≤ 2 * cap := by
      rw [abs_mul, abs_mul]
      calc
        _ ≤ 1 * 2 * cap := by gcongr
        _ = _ := by ring
    linarith [(abs_le.mp large).1]
  · apply block_coercive _ elliptic
    have large : |primitive (tail point) * potential (tail (tail point))| ≤ 2 * cap := by rw [abs_mul]; gcongr
    linarith [(abs_le.mp large).2]

theorem restrict_first {value : Index → Space dim → ℝ} (positive : 0 ≤ alpha)
    (first : Jets (fun idx => Lift.insert (Lift.insert (site idx))) alpha 1 (fun idx => totalValue (value idx))) :
    Jets site alpha 1 value := by
  let embed : Space dim →L[ℝ] Space ((dim+1)+1) := Lift.insert.comp Lift.insert
  have isometry (vec) : ‖embed vec‖ ≤ ‖vec‖ := by simp [embed]
  have same (idx) : totalValue (value idx) ∘ embed = value idx := by
    funext point
    simp [embed, totalValue, liftValue, firstValue, factor]
  have bounded := pull first.base embed (fun _ => rfl) isometry positive
  have base : Bounded site alpha value := bounded.congr (Near.all fun idx point => (congrFun (same idx) point).symm)
  refine ⟨base, fun index => ?_⟩
  have derivative := (pull first.fderiv.base embed (fun _ => rfl) isometry positive).linear
    (ContinuousLinearMap.apply ℝ ℝ (embed (axis index)))
  apply derivative.congr
  obtain ⟨radius, radPos, cap, nonneg, onBall⟩ := first.base
  refine ⟨radius, radPos, ?_⟩
  intro idx point mem
  have inBall : embed point ∈ ball (Lift.insert (Lift.insert (site idx))) radius := by
    simpa [embed, mem_ball, dist_eq_norm, ← map_sub] using mem
  have der := ((onBall.smooth idx _ inBall).differentiableAt (by simp)).hasFDerivAt.comp point embed.hasFDerivAt
  change fderiv ℝ (value idx) point (axis index) = _
  have restricted : fderiv ℝ (value idx) point = _ := (same idx) ▸ der.fderiv
  rw [restricted]; rfl

end Cartan.WeakTraceLiftControl

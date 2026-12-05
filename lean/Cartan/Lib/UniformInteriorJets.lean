import Cartan.Lib.PhysicalJetLinearization

noncomputable section

open Metric Set Filter
open scoped ContDiff Topology

namespace Cartan.DivergenceJets.Interior

variable {Index : Type} {dim : ℕ} {site : Index → Space dim}
  {First Second Target : Type} [NormedAddCommGroup First] [NormedSpace ℝ First]
  [NormedAddCommGroup Second] [NormedSpace ℝ Second] [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  {exponent : ℝ}

def Near (site : Index → Space dim) (pred : Index → Space dim → Prop) : Prop :=
  ∃ radius : ℝ, 0 < radius ∧ ∀ idx pos, pos ∈ ball (site idx) radius → pred idx pos

theorem Near.all {pred : Index → Space dim → Prop} (always : ∀ idx pos, pred idx pos) : Near site pred :=
  ⟨1, zero_lt_one, fun idx pos _ => always idx pos⟩

theorem Near.mono {left right : Index → Space dim → Prop} (near : Near site left)
    (implies : ∀ idx pos, left idx pos → right idx pos) : Near site right := by
  obtain ⟨radius, positive, holds⟩ := near
  exact ⟨radius, positive, fun idx pos member => implies idx pos (holds idx pos member)⟩

theorem Near.and {left right : Index → Space dim → Prop} (first : Near site left) (second : Near site right) :
    Near site (fun idx pos => left idx pos ∧ right idx pos) := by
  obtain ⟨rad, radPos, holds⟩ := first
  obtain ⟨size, sizePos, property⟩ := second
  exact ⟨min rad size, lt_min radPos sizePos, fun idx pos member =>
    ⟨holds idx pos (ball_subset_ball (min_le_left ..) member), property idx pos (ball_subset_ball (min_le_right ..) member)⟩⟩

theorem Near.germ {pred : Index → Space dim → Prop} (near : Near site pred) :
    Near site (fun idx pos => ∀ᶠ loc in 𝓝 pos, pred idx loc) := by
  obtain ⟨rad, positive, holds⟩ := near
  exact ⟨rad, positive, fun idx _ member => (isOpen_ball.eventually_mem member).mono (holds idx)⟩

def coordinate (family : Index → Space dim → Target) (index : Fin dim) (idx : Index) (pos : Space dim) : Target :=
  fderiv ℝ (family idx) pos (axis index)

structure OnBall (site : Index → Space dim) (exponent radius bound : ℝ)
    (family : Index → Space dim → Target) : Prop where
  smooth : ∀ idx pos, pos ∈ ball (site idx) radius → ContDiffAt ℝ ∞ (family idx) pos
  bounded : ∀ idx pos, pos ∈ ball (site idx) radius → ‖family idx pos‖ ≤ bound
  holder : ∀ idx pos, pos ∈ ball (site idx) radius → ∀ loc ∈ ball (site idx) radius,
    ‖family idx pos - family idx loc‖ ≤ bound * ‖pos - loc‖ ^ exponent

theorem OnBall.shrink {family : Index → Space dim → Target} {rad size bound : ℝ}
    (controlled : OnBall site exponent rad bound family) (smaller : size ≤ rad) : OnBall site exponent size bound family :=
  ⟨fun idx pos member => controlled.smooth idx pos (ball_subset_ball smaller member),
    fun idx pos member => controlled.bounded idx pos (ball_subset_ball smaller member),
    fun idx pos member loc inside => controlled.holder idx pos (ball_subset_ball smaller member) loc (ball_subset_ball smaller inside)⟩

def Bounded (site : Index → Space dim) (exponent : ℝ) (family : Index → Space dim → Target) : Prop :=
  ∃ radius > 0, ∃ bound ≥ 0, OnBall site exponent radius bound family

def Jets (site : Index → Space dim) (exponent : ℝ) : ℕ → (Index → Space dim → Target) → Prop
  | 0, family => Bounded site exponent family
  | order + 1, family => Bounded site exponent family ∧ ∀ index : Fin dim, Jets site exponent order (coordinate family index)

theorem Jets.base {order : ℕ} {family : Index → Space dim → Target} (jets : Jets site exponent order family) :
    Bounded site exponent family := by cases order with | zero => exact jets | succ _ => exact jets.1

theorem Bounded.smooth {family : Index → Space dim → Target} (bounded : Bounded site exponent family) :
    Near site (fun idx pos => ContDiffAt ℝ ∞ (family idx) pos) := by
  obtain ⟨rad, radPos, _, _, holds⟩ := bounded
  exact ⟨rad, radPos, holds.smooth⟩

theorem Jets.pred {order : ℕ} {family : Index → Space dim → Target} (jets : Jets site exponent (order + 1) family) :
    Jets site exponent order family := by
  induction order generalizing family with
  | zero => exact jets.1
  | succ order previous => exact ⟨jets.1, fun index => previous (jets.2 index)⟩

theorem Bounded.congr {left right : Index → Space dim → Target} (bounded : Bounded site exponent right)
    (equal : Near site (fun idx pos => left idx pos = right idx pos)) : Bounded site exponent left := by
  obtain ⟨rad, radPos, cap, capNonneg, holds⟩ := bounded
  obtain ⟨size, sizePos, eq⟩ := equal
  let gap := min rad size
  have bound := holds.shrink (show gap ≤ rad from min_le_left ..)
  have same (idx) (pos) (member : pos ∈ ball (site idx) gap) : left idx pos = right idx pos :=
    eq idx pos (ball_subset_ball (min_le_right ..) member)
  refine ⟨gap, lt_min radPos sizePos, cap, capNonneg, ?_, ?_, ?_⟩
  · exact fun idx pos member => (bound.smooth idx pos member).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem member).mono (same idx))
  · intro idx pos member; rw [same idx pos member]; exact bound.bounded idx pos member
  · intro idx pos member loc inside; rw [same idx pos member, same idx loc inside]; exact bound.holder idx pos member loc inside

theorem Jets.congr {left right : Index → Space dim → Target} {order : ℕ} (jets : Jets site exponent order right)
    (equal : Near site (fun idx pos => left idx pos = right idx pos)) : Jets site exponent order left := by
  induction order generalizing left right with
  | zero => exact jets.base.congr equal
  | succ order previous =>
    refine ⟨jets.1.congr equal, fun index => previous (jets.2 index) ?_⟩
    exact equal.germ.mono fun idx pos germ => congrArg (fun deriv : Space dim →L[ℝ] Target => deriv (axis index))
      (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) germ)

theorem Jets.const (order : ℕ) (value : Target) : Jets site exponent order (fun _ _ => value) := by
  have bounded (value : Target) : Bounded site exponent (fun _ _ => value) :=
    ⟨1, zero_lt_one, ‖value‖, norm_nonneg _, fun _ _ _ => contDiffAt_const, fun _ _ _ => le_rfl,
      fun _ _ _ _ _ => by simp; positivity⟩
  induction order generalizing value with
  | zero => exact bounded _
  | succ order previous =>
    exact ⟨bounded _, fun index => (previous 0).congr (Near.all fun _ _ => by simp [coordinate])⟩

theorem Bounded.add {first second : Index → Space dim → Target} (left : Bounded site exponent first)
    (right : Bounded site exponent second) : Bounded site exponent (fun idx pos => first idx pos + second idx pos) := by
  obtain ⟨rad, radPos, cap, capNonneg, bound⟩ := left
  obtain ⟨size, sizePos, coeff, coeffNonneg, est⟩ := right
  have firstOn := bound.shrink (min_le_left rad size)
  have secondOn := est.shrink (min_le_right rad size)
  refine ⟨min rad size, lt_min radPos sizePos, cap + coeff, add_nonneg capNonneg coeffNonneg,
    fun idx pos member => (firstOn.smooth idx pos member).add (secondOn.smooth idx pos member),
    fun idx pos member => (norm_add_le ..).trans (add_le_add (firstOn.bounded idx pos member) (secondOn.bounded idx pos member)), ?_⟩
  intro idx pos member loc inside
  rw [add_mul, show first idx pos + second idx pos - (first idx loc + second idx loc) =
      (first idx pos - first idx loc) + (second idx pos - second idx loc) by abel]
  exact (norm_add_le ..).trans (add_le_add (firstOn.holder _ _ member _ inside) (secondOn.holder _ _ member _ inside))

theorem Jets.add {order : ℕ} {first second : Index → Space dim → Target} (left : Jets site exponent order first)
    (right : Jets site exponent order second) : Jets site exponent order (fun idx pos => first idx pos + second idx pos) := by
  induction order generalizing first second with
  | zero => exact left.base.add right.base
  | succ order previous =>
    refine ⟨left.1.add right.1, fun index => (previous (left.2 index) (right.2 index)).congr ?_⟩
    apply (left.1.smooth.and right.1.smooth).mono
    intro idx pos regs
    exact congrArg (fun deriv : Space dim →L[ℝ] Target => deriv (axis index))
      (((regs.1.differentiableAt (by simp)).hasFDerivAt.add (regs.2.differentiableAt (by simp)).hasFDerivAt).fderiv)

theorem Bounded.linear {family : Index → Space dim → First} (bounded : Bounded site exponent family)
    (transform : First →L[ℝ] Target) : Bounded site exponent (fun idx pos => transform (family idx pos)) := by
  obtain ⟨rad, radPos, cap, capNonneg, bound⟩ := bounded
  refine ⟨rad, radPos, ‖transform‖ * cap, mul_nonneg (norm_nonneg _) capNonneg,
    fun idx pos member => transform.contDiff.contDiffAt.comp pos (bound.smooth idx pos member),
    fun idx pos member => (transform.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound.bounded idx pos member) (norm_nonneg _)), ?_⟩
  intro idx pos member loc inside
  rw [← map_sub, mul_assoc]
  exact (transform.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound.holder _ _ member _ inside) (norm_nonneg _))

theorem Jets.linear {order : ℕ} {family : Index → Space dim → First} (jets : Jets site exponent order family)
    (transform : First →L[ℝ] Target) : Jets site exponent order (fun idx pos => transform (family idx pos)) := by
  induction order generalizing family with
  | zero => exact jets.base.linear transform
  | succ order previous =>
    refine ⟨jets.1.linear transform, fun index => (previous (jets.2 index)).congr ?_⟩
    apply jets.1.smooth.mono
    intro idx pos reg
    exact congrArg (fun deriv : Space dim →L[ℝ] Target => deriv (axis index))
      ((transform.hasFDerivAt.comp pos (reg.differentiableAt (by simp)).hasFDerivAt).fderiv)

theorem Bounded.bilinear {first : Index → Space dim → First} {second : Index → Space dim → Second}
    (left : Bounded site exponent first) (right : Bounded site exponent second) (form : First →L[ℝ] Second →L[ℝ] Target) :
    Bounded site exponent (fun idx pos => form (first idx pos) (second idx pos)) := by
  obtain ⟨rad, radPos, cap, capNonneg, bound⟩ := left
  obtain ⟨size, sizePos, coeff, coeffNonneg, est⟩ := right
  have firstOn := bound.shrink (min_le_left rad size)
  have secondOn := est.shrink (min_le_right rad size)
  refine ⟨min rad size, lt_min radPos sizePos, 2 * (‖form‖ * cap * coeff), by positivity, ?_, ?_, ?_⟩
  · intro idx pos member; exact (form.contDiff.contDiffAt.comp pos (firstOn.smooth idx pos member)).clm_apply (secondOn.smooth idx pos member)
  · intro idx pos member
    calc
      _ ≤ ‖form‖ * ‖first idx pos‖ * ‖second idx pos‖ := form.le_opNorm₂ ..
      _ ≤ ‖form‖ * cap * coeff := by gcongr <;> first | exact firstOn.bounded _ _ member | exact secondOn.bounded _ _ member
      _ ≤ _ := by linarith [mul_nonneg (mul_nonneg (norm_nonneg form) capNonneg) coeffNonneg]
  · intro idx pos member loc inside
    let power := ‖pos - loc‖ ^ exponent
    have powerNonneg : 0 ≤ power := Real.rpow_nonneg (norm_nonneg _) _
    calc
      _ = ‖form (first idx pos) (second idx pos - second idx loc) + form (first idx pos - first idx loc) (second idx loc)‖ := by simp [map_sub]
      _ ≤ _ := norm_add_le ..
      _ ≤ ‖form‖ * cap * (coeff * power) + ‖form‖ * (cap * power) * coeff := by
        apply add_le_add ((form.le_opNorm₂ ..).trans _) ((form.le_opNorm₂ ..).trans _)
        · gcongr <;> first | exact firstOn.bounded _ _ member | exact secondOn.holder _ _ member _ inside
        · gcongr <;> first | exact firstOn.holder _ _ member _ inside | exact secondOn.bounded _ _ inside
      _ = _ := by dsimp [power]; ring

theorem Jets.bilinear {order : ℕ} {first : Index → Space dim → First} {second : Index → Space dim → Second}
    (left : Jets site exponent order first) (right : Jets site exponent order second) (form : First →L[ℝ] Second →L[ℝ] Target) :
    Jets site exponent order (fun idx pos => form (first idx pos) (second idx pos)) := by
  induction order generalizing first second with
  | zero => exact left.base.bilinear right.base form
  | succ order previous =>
    refine ⟨left.1.bilinear right.1 form, fun index => ?_⟩
    apply ((previous left.pred (right.2 index)).add (previous (left.2 index) right.pred)).congr
    apply (left.1.smooth.and right.1.smooth).mono
    intro idx pos reg
    unfold coordinate
    rw [form.fderiv_of_bilinear (reg.1.differentiableAt (by simp)) (reg.2.differentiableAt (by simp))]
    rfl

end Cartan.DivergenceJets.Interior

import Mathlib

noncomputable section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace Cartan.LocalProjectionContinuation

variable {Space : Type*} [NormedAddCommGroup Space] [InnerProductSpace ℝ Space]

def square (center point : Space) := dist point center ^ 2

structure NearMin (surface : Set Space) (radius : ℝ) (center point : Space) : Prop where
  mem : point ∈ surface
  near : dist point center ≤ radius
  minimizes : IsLocalMinOn (square center) surface point

structure Growth (surface centers : Set Space) (radius width factor : ℝ) : Prop where
  compact : IsCompact surface
  width_pos : 0 < width
  factor_pos : 0 < factor
  bound : ∀ {center point other}, center ∈ centers → NearMin surface radius center point → other ∈ surface →
    dist point other < width → factor * dist point other ^ 2 ≤ square center other - square center point

private theorem four_points (base next center target : Space) :
    square center next - square center base + (square target base - square target next) =
      2 * ⟪next - base, target - center⟫_ℝ := by
  simp only [square, dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right]
  ring

variable {surface centers : Set Space} {radius width factor : ℝ}

theorem nearby_minima {center target point other : Space} (growth : Growth surface centers radius width factor)
    (hc : center ∈ centers) (ht : target ∈ centers) (hp : NearMin surface radius center point)
    (ho : NearMin surface radius target other) (close : dist point other < width) :
    factor * dist point other ≤ dist center target := by
  have first := growth.bound hc hp ho.mem close
  have second := growth.bound ht ho hp.mem (dist_comm point other ▸ close)
  rw [dist_comm other point] at second
  have cs := real_inner_le_norm (other - point) (target - center)
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm other point, dist_comm target center] at cs
  rcases eq_or_lt_of_le (dist_nonneg (x := point) (y := other)) with zero | pos
  · simp [← zero, dist_nonneg]
  · exact le_of_mul_le_mul_right (a := dist point other)
      (by nlinarith only [first, second, four_points point other center target, cs]) pos

theorem next_minimum (growth : Growth surface centers radius width factor) {center target point : Space}
    (hc : center ∈ centers) (hp : NearMin surface radius center point)
    (small : 16 * dist center target < factor * width)
    (budget : dist point center + dist center target ≤ radius) :
    ∃ other, NearMin surface radius target other ∧ dist point other < width / 8 ∧
      dist other target ≤ dist point center + dist center target := by
  have delta : 0 < width / 4 := by linarith [growth.width_pos]
  let region := surface ∩ closedBall point (width / 4)
  have hpoint : point ∈ region := ⟨hp.mem, mem_closedBall_self delta.le⟩
  obtain ⟨other, hother, minimum⟩ := (growth.compact.inter_right isClosed_closedBall).exists_isMinOn
    ⟨point, hpoint⟩ (f := square target) (by unfold square; fun_prop)
  have atPoint := isMinOn_iff.mp minimum point hpoint
  have hb : dist point other ≤ width / 4 := by simpa [dist_comm point] using hother.2
  have localBound := growth.bound hc hp hother.1 (show dist point other < width by linarith [growth.width_pos])
  have cs := real_inner_le_norm (other - point) (target - center)
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm other point, dist_comm target center] at cs
  have close : dist point other < width / 8 := by
    by_contra! large
    have pos : 0 < dist point other := by linarith [growth.width_pos]
    have h : factor * dist point other ≤ 2 * dist center target := le_of_mul_le_mul_right (a := dist point other)
      (by nlinarith only [localBound, atPoint, four_points point other center target, cs]) pos
    nlinarith only [h, small, mul_le_mul_of_nonneg_left large growth.factor_pos.le]
  have inside : other ∈ ball point (width / 4) := by
    rw [mem_ball, dist_comm]
    linarith
  have hnear : dist other target ≤ dist point center + dist center target :=
    ((sq_le_sq₀ dist_nonneg dist_nonneg).mp atPoint).trans (dist_triangle ..)
  refine ⟨other, ⟨hother.1, hnear.trans budget, ?_⟩, close, hnear⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds inside)] with arg harg hball
  exact isMinOn_iff.mp minimum arg ⟨harg, ball_subset_closedBall hball⟩

abbrev Pairs (surface centers : Set Space) (radius : ℝ) :=
  {pair : Space × Space // pair.1 ∈ surface ∧ pair.2 ∈ centers ∧ dist pair.1 pair.2 ≤ radius}

private theorem interpolate_min {start finish : Space} {part : ℝ} (ht : part ∈ Icc (0 : ℝ) 1)
    (minimum : IsLocalMinOn (square finish) surface start) :
    IsLocalMinOn (square (AffineMap.lineMap start finish part)) surface start := by
  filter_upwards [minimum] with other low
  change square finish start ≤ square finish other at low
  change square _ start ≤ square _ other
  have eqn := four_points start other start (AffineMap.lineMap start finish part)
  have old := four_points start other start finish
  simp only [AffineMap.lineMap_apply_module', add_sub_cancel_right, real_inner_smul_right] at eqn
  have self : square start start = 0 := by simp [square]
  rw [self] at eqn old
  have nonneg : 0 ≤ square start other := sq_nonneg _
  rw [AffineMap.lineMap_apply_module']
  nlinarith only [eqn, congrArg (part * ·) old, mul_nonneg (sub_nonneg.mpr ht.2) nonneg,
    mul_le_mul_of_nonneg_left low ht.1]

theorem selector (growth : Growth surface centers radius width factor) (radiusPos : 0 < radius)
    (included : surface ⊆ centers) (convex : Convex ℝ centers) :
    ∃ pick : Pairs surface centers radius → Space, Continuous pick ∧ ∀ pair,
      NearMin surface radius pair.val.2 (pick pair) ∧ dist (pick pair) pair.val.2 ≤ dist pair.val.1 pair.val.2 ∧
      (IsLocalMinOn (square pair.val.2) surface pair.val.1 → pick pair = pair.val.1) := by
  obtain ⟨count, large⟩ := exists_nat_gt (16 * radius / (factor * width))
  have fw := mul_pos growth.factor_pos growth.width_pos
  have countPos : (0 : ℝ) < count := lt_trans (div_pos (by positivity) fw) large
  have lineSmall : 16 * radius / count < factor * width := by
    apply (div_lt_iff₀ countPos).mpr
    linarith only [(div_lt_iff₀ fw).mp large]
  let centerAt (index : ℕ) (pair : Pairs surface centers radius) :=
    AffineMap.lineMap pair.val.1 pair.val.2 ((index : ℝ) / count)
  have atZero (pair : Pairs surface centers radius) : centerAt 0 pair = pair.val.1 := by simp [centerAt]
  have atEnd (pair : Pairs surface centers radius) : centerAt count pair = pair.val.2 := by simp [centerAt, countPos.ne']
  have timeMem {index : ℕ} (within : index ≤ count) : (index : ℝ) / count ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one countPos).mpr (by exact_mod_cast within)⟩
  have centerMem {index : ℕ} (within : index ≤ count) (pair : Pairs surface centers radius) : centerAt index pair ∈ centers :=
    convex.lineMap_mem (included pair.property.1) pair.property.2.1 (timeMem within)
  have centerCont (index : ℕ) : Continuous (centerAt index) := by simp only [centerAt, AffineMap.lineMap_apply_module']; fun_prop
  have step (index : ℕ) (pair : Pairs surface centers radius) :
      dist (centerAt index pair) (centerAt (index + 1) pair) = dist pair.val.1 pair.val.2 / count := by
    rw [dist_eq_norm]
    simp only [centerAt, AffineMap.lineMap_apply_module', add_sub_add_right_eq_sub, ← sub_smul, Nat.cast_add, Nat.cast_one]
    rw [show (index : ℝ) / count - (index + 1) / count = -(1 / count) by ring, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), ← dist_eq_norm, dist_comm]; ring
  have level (index : ℕ) (within : index ≤ count) : ∃ choice : Pairs surface centers radius → Space,
      Continuous choice ∧ ∀ pair, NearMin surface radius (centerAt index pair) (choice pair) ∧
      dist (choice pair) (centerAt index pair) ≤ (index : ℝ) / count * dist pair.val.1 pair.val.2 ∧
      (IsLocalMinOn (square pair.val.2) surface pair.val.1 → choice pair = pair.val.1) := by
    induction index with
    | zero =>
      refine ⟨fun pair => pair.val.1, by fun_prop, fun pair => ?_⟩
      rw [atZero]
      refine ⟨⟨pair.property.1, by simpa using radiusPos.le, IsMinOn.isLocalMinOn ?_⟩, by simp, fun _ => rfl⟩
      exact isMinOn_iff.mpr fun other _ => by simp [square]
    | succ index previous =>
      have withinOld := Nat.le_trans (Nat.le_succ index) within
      obtain ⟨choice, continuous, good⟩ := previous withinOld
      have boundSum (pair : Pairs surface centers radius) :
          dist (choice pair) (centerAt index pair) + dist (centerAt index pair) (centerAt (index + 1) pair) ≤
          ((index + 1 : ℕ) : ℝ) / count * dist pair.val.1 pair.val.2 := by
        rw [step, Nat.cast_add, Nat.cast_one, add_div, add_mul, one_div, ← div_eq_inv_mul]
        exact add_le_add (good pair).2.1 le_rfl
      have available (pair : Pairs surface centers radius) :
          dist (choice pair) (centerAt index pair) + dist (centerAt index pair) (centerAt (index + 1) pair) ≤ radius :=
        (boundSum pair).trans ((mul_le_of_le_one_left dist_nonneg (timeMem within).2).trans pair.property.2.2)
      have small (pair : Pairs surface centers radius) : 16 * dist (centerAt index pair) (centerAt (index + 1) pair) < factor * width := by
        rw [step, ← mul_div_assoc]
        exact lt_of_le_of_lt (by gcongr; exact pair.property.2.2) lineSmall
      choose next hnext hclose hcost using fun pair => next_minimum growth (centerMem withinOld pair)
        (good pair).1 (small pair) (available pair)
      refine ⟨next, ?_, fun pair => ⟨hnext pair, (hcost pair).trans (boundSum pair), fun fixed => ?_⟩⟩
      · apply continuous_iff_continuousAt.mpr
        intro pair
        apply Metric.continuousAt_iff'.mpr
        intro eps heps
        filter_upwards [(Metric.continuousAt_iff'.mp (continuous.continuousAt (x := pair))) (width / 2) (by linarith [growth.width_pos]),
          (Metric.continuousAt_iff'.mp ((centerCont (index + 1)).continuousAt (x := pair))) (factor * eps) (mul_pos growth.factor_pos heps)]
          with other oldClose centersClose
        have pointsClose : dist (next other) (next pair) < width := by
          linarith only [dist_triangle (next other) (choice other) (next pair), dist_triangle (choice other) (choice pair) (next pair),
            dist_comm (next other) (choice other), hclose other, hclose pair, oldClose, growth.width_pos]
        exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (nearby_minima growth (centerMem within other) (centerMem within pair)
          (hnext other) (hnext pair) pointsClose) centersClose) growth.factor_pos.le
      · have old := (good pair).2.2 fixed
        have ox : NearMin surface radius (centerAt (index + 1) pair) pair.val.1 :=
          ⟨pair.property.1, by rw [← old]; exact (dist_triangle ..).trans (available pair), interpolate_min (timeMem within) fixed⟩
        have close : dist pair.val.1 (next pair) < width := by rw [← old]; linarith [hclose pair, growth.width_pos]
        have same := nearby_minima growth (centerMem within pair) (centerMem within pair) ox (hnext pair) close
        rw [dist_self] at same
        exact (dist_le_zero.mp (nonpos_of_mul_nonpos_right same growth.factor_pos)).symm
  obtain ⟨pick, cont, spec⟩ := level count le_rfl
  exact ⟨pick, cont, fun pair => by simpa [atEnd, countPos.ne'] using spec pair⟩

private theorem propagate {Param : Type*} [TopologicalSpace Param] [PreconnectedSpace Param]
    (growth : Growth surface centers radius width factor) {left right center : Param → Space}
    (lc : Continuous left) (rc : Continuous right) (cm : ∀ arg, center arg ∈ centers)
    (lm : ∀ arg, NearMin surface radius (center arg) (left arg))
    (rm : ∀ arg, NearMin surface radius (center arg) (right arg)) {initial : Param} (same : left initial = right initial) :
    ∀ arg, left arg = right arg := by
  have equivalence (arg : Param) : left arg = right arg ↔ dist (left arg) (right arg) < width := by
    refine ⟨fun eq => by simpa [eq] using growth.width_pos, fun near => ?_⟩
    have b := nearby_minima growth (cm arg) (cm arg) (lm arg) (rm arg) near
    rw [dist_self] at b
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right b growth.factor_pos)
  have op : IsOpen {arg | left arg = right arg} := by
    simpa only [equivalence] using (isOpen_lt (lc.dist rc) (continuous_const (y := width)))
  have full := IsClopen.eq_univ ⟨isClosed_eq lc rc, op⟩ ⟨initial, same⟩
  intro arg
  change arg ∈ {site | left site = right site}
  rw [full]; trivial

theorem ball_component_minimum {Param : Type*} [TopologicalSpace Param] [PreconnectedSpace Param]
    (growth : Growth surface centers radius width factor) (radiusPos : 0 < radius)
    (included : surface ⊆ centers) (convex : Convex ℝ centers) {path : Param → Space} (cont : Continuous path)
    (onSurface : ∀ time, path time ∈ surface) (initial final : Param)
    (small : ∀ time, dist (path initial) (path time) ≤ 2 * radius) {target : Space}
    (allowed : target ∈ centers) (nearLeft : dist (path initial) target ≤ radius)
    (nearRight : dist (path final) target ≤ radius) (foot : IsLocalMinOn (square target) surface (path initial)) :
    dist (path initial) target ≤ dist (path final) target := by
  obtain ⟨pick, continuous, spec⟩ := selector growth radiusPos included convex
  let middle (time : Param) := midpoint ℝ (path initial) (path time)
  have allowedMid (time : Param) : middle time ∈ centers := convex.midpoint_mem (included (onSurface initial)) (included (onSurface time))
  have leftNear (time : Param) : dist (path initial) (middle time) ≤ radius := by
    norm_num [middle, dist_left_midpoint, Real.norm_eq_abs]
    linarith [small time]
  have rightNear (time : Param) : dist (path time) (middle time) ≤ radius := by
    norm_num [middle, dist_right_midpoint, Real.norm_eq_abs]
    linarith [small time]
  let left (time : Param) : Pairs surface centers radius := ⟨(path initial, middle time), onSurface initial, allowedMid time, leftNear time⟩
  let right (time : Param) : Pairs surface centers radius := ⟨(path time, middle time), onSurface time, allowedMid time, rightNear time⟩
  have mc : Continuous middle := by simp only [middle, midpoint_eq_smul_add]; fun_prop
  have lc : Continuous left := (continuous_const.prodMk mc).subtype_mk _
  have rc : Continuous right := (cont.prodMk mc).subtype_mk _
  have atMiddle := propagate growth (continuous.comp lc) (continuous.comp rc) allowedMid
    (fun arg => (spec (left arg)).1) (fun arg => (spec (right arg)).1) (initial := initial) rfl final
  let lens := (centers ∩ closedBall (path initial) radius) ∩ closedBall (path final) radius
  have lensConvex : Convex ℝ lens := (convex.inter (convex_closedBall ..)).inter (convex_closedBall ..)
  let : PreconnectedSpace lens := isPreconnected_iff_preconnectedSpace.mp lensConvex.isPreconnected
  let lhs (center : lens) : Pairs surface centers radius :=
    ⟨(path initial, center.val), onSurface initial, center.property.1.1, (dist_comm (path initial) center.val).trans_le center.property.1.2⟩
  let rhs (center : lens) : Pairs surface centers radius :=
    ⟨(path final, center.val), onSurface final, center.property.1.1, (dist_comm (path final) center.val).trans_le center.property.2⟩
  have lhsCont : Continuous lhs := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have rhsCont : Continuous rhs := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have ball_mem {first second : Space} (h : dist first second ≤ radius) : second ∈ closedBall first radius :=
    mem_closedBall.mpr ((dist_comm ..).trans_le h)
  let old : lens := ⟨middle final, ⟨allowedMid final, ball_mem (leftNear final)⟩, ball_mem (rightNear final)⟩
  let goal : lens := ⟨target, ⟨allowed, ball_mem nearLeft⟩, ball_mem nearRight⟩
  have atTarget := propagate growth (continuous.comp lhsCont) (continuous.comp rhsCont) (fun arg => arg.property.1.1)
    (fun arg => (spec (lhs arg)).1) (fun arg => (spec (rhs arg)).1) (initial := old) atMiddle goal
  have fixed : pick (lhs goal) = path initial := (spec (lhs goal)).2.2 foot
  rw [← fixed, show pick (lhs goal) = pick (rhs goal) from atTarget]
  exact (spec (rhs goal)).2.1

end Cartan.LocalProjectionContinuation

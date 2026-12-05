import Cartan.Lib.PhysicalOrderedPairReduction
import Cartan.Lib.UnitSpeedChordComparison

noncomputable section

open Real Set
open scoped InnerProductSpace

namespace Cartan.PhysicalSectionDistanceSupport

open PhysicalOrderedPairReduction UnitSpeedChordComparison

abbrev domain := latitudes ×ˢ labels
abbrev source (pair : ℝ × ℝ) := sourceSection pair.1 pair.2
abbrev frameAt (center : PhysicalCenter) (pair : ℝ × ℝ) := physicalFrame center pair.1 pair.2

theorem source_norm (pair : ℝ × ℝ) : ‖source pair‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [source, sourceSection, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  linear_combination Real.sin pair.1 ^ 2 * Real.sin_sq_add_cos_sq pair.2 + Real.sin_sq_add_cos_sq pair.1

theorem angle_le_chord {Space : Type*} [NormedAddCommGroup Space] [InnerProductSpace ℝ Space]
    {left right : Space} (hu : ‖left‖ = 1) (hv : ‖right‖ = 1) :
    InnerProductGeometry.angle left right ≤ Real.pi / 2 * ‖left - right‖ := by
  let angle := InnerProductGeometry.angle left right
  have angleLo : 0 ≤ angle := InnerProductGeometry.angle_nonneg ..
  have angleHi : angle ≤ Real.pi := InnerProductGeometry.angle_le_pi ..
  have half := Real.mul_le_sin (show 0 ≤ angle / 2 by positivity) (show angle / 2 ≤ Real.pi / 2 by linarith)
  have cosine : Real.cos angle = ⟪left, right⟫_ℝ := by simp [angle, InnerProductGeometry.cos_angle, hu, hv]
  have trig := Real.cos_two_mul_eq_one_sub (angle / 2)
  rw [show 2 * (angle / 2) = angle by ring, cosine] at trig
  have normEq : ‖left - right‖ = 2 * Real.sin (angle / 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])))).mp
    rw [norm_sub_sq_real, hu, hv]
    nlinarith only [trig]
  change angle ≤ _
  rw [normEq]
  have eq : 2 / Real.pi * (angle / 2) = angle / Real.pi := by ring
  rw [eq] at half
  linarith [(div_le_iff₀ Real.pi_pos).mp half]

structure SectionDistances (center : PhysicalCenter) (dim : ℕ) (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) : Prop where
  self : ∀ anchor ∈ domain, dist anchor anchor = 0
  continuous : ∀ anchor ∈ domain, ContinuousOn (dist anchor) domain
  sourceComparison : ∀ anchor ∈ domain, ∀ target ∈ domain,
    dist anchor target ≤ 7 * (Real.pi / 2 * ‖source anchor - source target‖)
  minimizing : ∀ anchor ∈ domain, ∀ target ∈ domain,
    (frameAt center target).1 - (frameAt center anchor).1 ≠ 0 →
    0 < dist anchor target ∧ ∃ curve velocity accel : ℝ → Vec 4,
      Arc curve velocity accel (dist anchor target) (acceleration dim) ∧
      curve 0 = (frameAt center anchor).1 ∧ curve (dist anchor target) = (frameAt center target).1 ∧
      ⟪(frameAt center anchor).2, velocity 0⟫_ℝ = 0

theorem rectangle_cutoff {dist : (ℝ × ℝ) → ℝ} {lo hi : ℝ × ℝ} (hlo : lo ∈ domain) (hhi : hi ∈ domain)
    (continuous : ContinuousOn dist domain) (self : dist lo = 0) {limit : ℝ} (pos : 0 < limit)
    (excludes : ∀ pair ∈ uIcc lo.1 hi.1 ×ˢ uIcc lo.2 hi.2, dist pair ≠ limit) : dist hi < limit := by
  let path := fun time : ℝ => (AffineMap.lineMap lo.1 hi.1 time, AffineMap.lineMap lo.2 hi.2 time)
  have pathCont : Continuous path := by simp only [path, AffineMap.lineMap_apply_ring']; fun_prop
  have inside {time : ℝ} (htime : time ∈ Icc 0 1) : path time ∈ uIcc lo.1 hi.1 ×ˢ uIcc lo.2 hi.2 :=
    ⟨(convex_uIcc _ _).lineMap_mem left_mem_uIcc right_mem_uIcc htime,
     (convex_uIcc _ _).lineMap_mem left_mem_uIcc right_mem_uIcc htime⟩
  have comp : ContinuousOn (dist ∘ path) (Icc 0 1) := continuous.comp pathCont.continuousOn
    fun time htime => ⟨uIcc_subset_Icc hlo.1 hhi.1 (inside htime).1, uIcc_subset_Icc hlo.2 hhi.2 (inside htime).2⟩
  by_contra! beyond
  have hits : limit ∈ Icc ((dist ∘ path) 0) ((dist ∘ path) 1) := by simpa [path, self] using And.intro pos.le beyond
  obtain ⟨time, htime, equality⟩ := intermediate_value_Icc zero_le_one comp hits
  exact excludes (path time) (inside htime) equality

theorem ordered_support {center : PhysicalCenter} {dim : ℕ} {dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (check : baseChord dim center) (hd : SectionDistances center dim dist)
    (zeroDistance : ∀ anchor ∈ domain, ∀ target ∈ domain, (frameAt center target).1 = (frameAt center anchor).1 →
      dist anchor target ≤ 0) : PhysicalTubeTransfer.OrderedSupport center := by
  apply ordered_of_near check
  intro beta hbeta label hlabel otherBeta hotherBeta otherLabel hotherLabel near
  let anchor := (beta, label)
  let target := (otherBeta, otherLabel)
  have ha : anchor ∈ domain := ⟨hbeta, ⟨by linarith [hlabel.1, Real.pi_pos], hlabel.2⟩⟩
  have ht : target ∈ domain := ⟨hotherBeta, hotherLabel⟩
  let bound := acceleration dim
  have positive : 0 < bound := acceleration_pos dim
  have short : dist anchor target < Real.pi / bound := by
    rcases near with close | box
    · have hu := hd.sourceComparison anchor ha target ht
      change ‖source anchor - source target‖ < 2 / (7 * bound) at close
      have limit : 7 * (Real.pi / 2 * (2 / (7 * bound))) = Real.pi / bound := by ring
      apply lt_of_le_of_lt hu
      rw [← limit]
      gcongr
    · apply rectangle_cutoff ha ht (hd.continuous anchor ha) (hd.self anchor ha) (div_pos Real.pi_pos positive)
      intro pair hpair reaches
      have hp : pair ∈ domain := ⟨uIcc_subset_Icc ha.1 ht.1 hpair.1, uIcc_subset_Icc ha.2 ht.2 hpair.2⟩
      have nonzero : (frameAt center pair).1 - (frameAt center anchor).1 ≠ 0 := by
        intro eq
        have zero := zeroDistance anchor ha pair hp (sub_eq_zero.mp eq)
        exact (div_pos Real.pi_pos positive).not_ge (reaches ▸ zero)
      obtain ⟨_, curve, velocity, accel, arc, start, finish, _⟩ := hd.minimizing anchor ha pair hp nonzero
      rw [reaches] at arc finish
      have lower := cutoff_chord arc positive
      rw [finish, start] at lower
      exact (not_lt_of_ge lower) (box pair.1 hpair.1 pair.2 hpair.2)
  intro nonzero
  obtain ⟨lenPos, curve, velocity, accel, arc, start, finish, perp⟩ := hd.minimizing anchor ha target ht nonzero
  have slack : bound * Real.pi ^ 2 < 4 * 49 := by
    have boundHi : bound ≤ 17 := by dsimp [bound, acceleration]; split <;> norm_num
    nlinarith only [mul_le_mul_of_nonneg_right boundHi (sq_nonneg Real.pi),
      sq_lt_sq' (by linarith [Real.pi_pos] : -(3.15 : ℝ) < Real.pi) Real.pi_lt_d2]
  rw [← finish, ← start] at nonzero ⊢
  exact support arc lenPos.le positive short.le (normal_norm_le_one center beta label) perp slack nonzero

end Cartan.PhysicalSectionDistanceSupport

import Cartan.Spec.binding_polar_disk_graph_inverse
import Mathlib.Topology.MetricSpace.Contracting

open Set Metric

namespace Cartan.Proof

private theorem polarDiskPreimage {projection : Vec 5 → Vec 5} {width : ℝ}
    (widthPos : 0 < width) (atZero : projection 0 = 0)
    (perturbation : LipschitzOnWith (1 / 2) (fun key => projection key - key) (closedBall 0 width))
    (matrix : Vec 5) (small : matrix ∈ ball 0 (width / 8)) :
    ∃ key ∈ closedBall 0 width, projection key = matrix := by
  have zeroMem : (0 : Vec 5) ∈ closedBall 0 width := by simpa [mem_closedBall] using widthPos.le
  have matrixBound : ‖matrix‖ < width / 8 := by simpa [mem_ball] using small
  let step (key : Vec 5) := matrix - (projection key - key)
  have maps : MapsTo step (closedBall 0 width) (closedBall 0 width) := by
    intro key keyMem
    have errorBound : ‖projection key - key‖ ≤ (1 / 2 : ℝ) * ‖key‖ := by
      simpa [atZero] using perturbation.dist_le_mul key keyMem 0 zeroMem
    rw [mem_closedBall, dist_zero_right] at keyMem ⊢
    calc
      ‖step key‖ ≤ ‖matrix‖ + ‖projection key - key‖ := norm_sub_le _ _
      _ ≤ width := by linarith
  have contraction : ContractingWith (1 / 2) (maps.restrict step _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro left right
    change dist (matrix - (projection left.val - left.val))
      (matrix - (projection right.val - right.val)) ≤ _ * dist left.val right.val
    rw [dist_sub_left]
    exact perturbation.dist_le_mul _ left.property _ right.property
  obtain ⟨key, keyMem, fixed, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete maps contraction zeroMem (edist_ne_top _ _)
  refine ⟨key, keyMem, ?_⟩
  change matrix - (projection key - key) = key at fixed
  calc
    projection key = key + (projection key - key) := by abel
    _ = matrix := (sub_eq_iff_eq_add.mp fixed).symm

private theorem polarDiskDist {projection : Vec 5 → Vec 5} {width : ℝ}
    (perturbation : LipschitzOnWith (1 / 2) (fun key => projection key - key) (closedBall 0 width))
    {left right : Vec 5} (leftMem : left ∈ closedBall 0 width) (rightMem : right ∈ closedBall 0 width) :
    dist left right ≤ 2 * dist (projection left) (projection right) := by
  have errorBound : ‖(projection left - left) - (projection right - right)‖ ≤
      (1 / 2 : ℝ) * ‖left - right‖ := by
    simpa [dist_eq_norm] using perturbation.dist_le_mul _ leftMem _ rightMem
  have triangle : ‖left - right‖ ≤ ‖projection left - projection right‖ +
      ‖(projection left - left) - (projection right - right)‖ := by
    calc
      ‖left - right‖ = ‖(projection left - projection right) -
          ((projection left - left) - (projection right - right))‖ := by congr 1 <;> abel
      _ ≤ _ := norm_sub_le _ _
  simp only [dist_eq_norm]
  linarith

theorem binding_polar_disk_graph_inverse : Cartan.Spec.binding_polar_disk_graph_inverse := by
  classical
  intro dim surface width bound projection vertical widthPos _ disk
  let key (matrix : Vec 5) := if small : matrix ∈ ball 0 (width / 8) then
    (polarDiskPreimage widthPos disk.matrix_zero disk.perturbation matrix small).choose else 0
  have keySpec {matrix : Vec 5} (small : matrix ∈ ball 0 (width / 8)) :
      key matrix ∈ closedBall 0 width ∧ projection (key matrix) = matrix := by
    simpa only [key, dif_pos small] using
      (polarDiskPreimage widthPos disk.matrix_zero disk.perturbation matrix small).choose_spec
  have uniqueKey {left right : Vec 5} (leftMem : left ∈ closedBall 0 width)
      (rightMem : right ∈ closedBall 0 width) (same : projection left = projection right) : left = right := by
    simpa [same] using polarDiskDist disk.perturbation leftMem rightMem
  have zeroMem : (0 : Vec 5) ∈ closedBall 0 width := by simpa [mem_closedBall] using widthPos.le
  have zeroSmall : (0 : Vec 5) ∈ ball 0 (width / 8) := by simp [mem_ball, widthPos]
  have keyZero : key 0 = 0 := uniqueKey (keySpec zeroSmall).1 zeroMem
    ((keySpec zeroSmall).2.trans disk.matrix_zero.symm)
  refine ⟨fun matrix => vertical (key matrix), ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa only [keyZero] using disk.scalar_zero
  · intro matrix small
    obtain ⟨keyMem, projected⟩ := keySpec small
    have near := polarDiskDist disk.perturbation keyMem zeroMem
    simp only [projected, disk.matrix_zero, dist_zero_right] at near
    have radial := disk.radial (key matrix) keyMem
    have scalarBound : |vertical (key matrix)| ≤ ‖key matrix‖ := by
      apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      rw [sq_abs]
      linarith [sq_nonneg ‖projection (key matrix)‖]
    have matrixBound : ‖matrix‖ < width / 8 := by simpa [mem_ball] using small
    change |vertical (key matrix)| ≤ width / 2 / 2
    linarith
  · intro matrix small value valueBound axis unitAxis
    have matrixBound : ‖matrix‖ < width / 8 := by simpa [mem_ball] using small
    have inside : ‖matrix‖ ^ 2 + value ^ 2 < width ^ 2 := by
      have matrixSq := (sq_lt_sq₀ (norm_nonneg matrix) (by positivity : 0 ≤ width / 8)).2 matrixBound
      have valueSq := (sq_lt_sq₀ (abs_nonneg value) (by positivity : 0 ≤ width / 2)).2 valueBound
      rw [sq_abs] at valueSq
      nlinarith [sq_nonneg width]
    rw [disk.orbit matrix value inside axis unitAxis]
    obtain ⟨keyMem, projected⟩ := keySpec small
    constructor
    · rintro ⟨other, otherMem, otherProjected, otherValue⟩
      exact otherValue.symm.trans (congrArg vertical (uniqueKey otherMem keyMem (otherProjected.trans projected.symm)))
    · intro equal
      exact ⟨key matrix, keyMem, projected, equal.symm⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro left leftSmall right rightSmall
    obtain ⟨leftMem, leftProjected⟩ := keySpec leftSmall
    obtain ⟨rightMem, rightProjected⟩ := keySpec rightSmall
    have near := polarDiskDist disk.perturbation leftMem rightMem
    rw [leftProjected, rightProjected] at near
    calc
      dist (vertical (key left)) (vertical (key right)) ≤ (bound : ℝ) * dist (key left) (key right) :=
        disk.scalar_lip.dist_le_mul _ leftMem _ rightMem
      _ ≤ (bound : ℝ) * (2 * dist left right) := mul_le_mul_of_nonneg_left near bound.coe_nonneg
      _ = _ := by push_cast; ring

end Cartan.Proof

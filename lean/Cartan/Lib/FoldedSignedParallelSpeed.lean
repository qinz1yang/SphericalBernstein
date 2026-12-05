import Cartan.Lib.FoldedMeridianParallelFrame

noncomputable section

open Set

namespace Cartan.FoldedSignedParallelSpeed

open FoldedSquareTube FoldedMeridianParallelFrame

private abbrev topLabel : ℝ := Real.pi / 6

private def reflectLinear : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun point := !₂[point 0, -point 1, -point 2]
  map_add' first second := by ext index; fin_cases index <;> simp [add_comm]
  map_smul' scalar point := by ext index; fin_cases index <;> simp

private def reflectMap := LinearMap.toContinuousLinearMap reflectLinear

private theorem reflect_isometry (point : Vec 3) : ‖reflectMap point‖ = ‖point‖ := by
  change ‖(!₂[point 0, -point 1, -point 2] : Vec 3)‖ = ‖point‖
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

private theorem reflect_cross (point velocity : Vec 3) :
    crossVec (reflectMap point) (-reflectMap velocity) = -reflectMap (crossVec point velocity) := by
  ext index
  fin_cases index <;> simp [reflectMap, reflectLinear, crossVec, cross_apply]
  ring

private theorem reflect_parallel {points : Field (Vec 3)} {time label : ℝ}
    (chart : FoldedMeridian.SignedSection (points time)) (mem : label ∈ labels) (height : ℝ) :
    parallelSlice points time (-label) height = reflectMap (parallelSlice points time label (-height)) := by
  let curve := points time
  have even : (fun arg => curve (-arg)) = reflectMap ∘ curve := funext chart.reflect
  have diff := (chart.contDiffAt label mem).differentiableAt (by norm_num)
  have vel := (reflectMap.hasFDerivAt.comp_hasDerivAt label diff.hasDerivAt).deriv
  change deriv (reflectMap ∘ curve) label = reflectMap (deriv curve label) at vel
  rw [← even, deriv_comp_neg] at vel
  have negVel : deriv curve (-label) = -reflectMap (deriv curve label) := neg_eq_iff_eq_neg.mp vel
  have pos : curve (-label) = reflectMap (curve label) := chart.reflect label
  have normal : normalOf curve (-label) = -reflectMap (normalOf curve label) := by
    simp only [normalOf, pos, negVel, reflect_cross, direction, norm_neg, reflect_isometry,
      map_smul, smul_neg]
  change Real.cos height • curve (-label) + Real.sin height • normalOf curve (-label) =
    reflectMap (Real.cos (-height) • curve label + Real.sin (-height) • normalOf curve label)
  rw [pos, normal, Real.cos_neg, Real.sin_neg, map_add, map_smul, map_smul, smul_neg, neg_smul]

theorem signed_parallel_lipschitz {points : Field (Vec 3)} {time param : ℝ}
    (chart : FoldedMeridian.SignedSection (points time))
    (immersed : ∀ arg ∈ labels, deriv (points time) arg ≠ 0)
    (regular : ∀ label ∈ Ioo (0 : ℝ) topLabel, ∀ height ∈ heights,
      sheetBounds points param time label height ∧ (measureSlice points param time label).length ≤ 8)
    {height : ℝ} (allowed : height ∈ heights) {first second : ℝ} (left : first ∈ labels) (right : second ∈ labels) :
    dist (parallelSlice points time first height) (parallelSlice points time second height) ≤ 16 * dist first second := by
  let parallel := fun angle label => parallelSlice points time label angle
  have topPos : (0 : ℝ) < topLabel := by unfold topLabel; positivity
  have extendHalf : Icc (0 : ℝ) topLabel ⊆ labels := Icc_subset_Icc (neg_nonpos.mpr topPos.le) le_rfl
  have negateHeight {angle : ℝ} (ha : angle ∈ heights) : -angle ∈ heights := by
    apply abs_le.mp
    rwa [abs_neg, abs_le]
  have positive (angle : ℝ) (ha : angle ∈ heights) : LipschitzOnWith 16 (parallel angle) (Icc 0 topLabel) := by
    have chain (label : ℝ) (mem : label ∈ labels) : HasDerivAt (parallel angle)
        (Real.cos angle • deriv (points time) label + Real.sin angle • deriv (normalOf (points time)) label) label :=
      (((chart.contDiffAt label mem).differentiableAt (by norm_num)).hasDerivAt.const_smul (Real.cos angle)).add
        ((normal_differentiable chart mem (immersed label mem)).hasDerivAt.const_smul (Real.sin angle))
    have openLip : LipschitzOnWith 16 (parallel angle) (Ioo 0 topLabel) := by
      apply (convex_Ioo 0 topLabel).lipschitzOnWith_of_nnnorm_deriv_le
      · exact fun label mem => (chain label (extendHalf (Ioo_subset_Icc_self mem))).differentiableAt
      intro label mem
      have full := extendHalf (Ioo_subset_Icc_self mem)
      let curvature := (measureSlice points param time label).curv 0
      have pos : 0 < Real.cos angle - curvature * Real.sin angle := (regular label mem angle ha).1.2.2.2.2.2 0
      have negBound : 0 < Real.cos (-angle) - curvature * Real.sin (-angle) :=
        (regular label mem (-angle) (negateHeight ha)).1.2.2.2.2.2 0
      rw [Real.cos_neg, Real.sin_neg, mul_neg, sub_neg_eq_add] at negBound
      have rate : deriv (normalOf (points time)) label = (-curvature) • deriv (points time) label :=
        normal_rate chart immersed full
      have speed : ‖deriv (points time) label‖ ≤ 8 := (regular label mem angle ha).2
      change ‖deriv (parallel angle) label‖ ≤ (16 : ℝ)
      rw [(chain label full).deriv, rate, smul_smul, ← add_smul, norm_smul, Real.norm_eq_abs,
        show Real.cos angle + Real.sin angle * -curvature = Real.cos angle - curvature * Real.sin angle by ring,
        abs_of_pos pos]
      exact (mul_le_mul (by linarith [Real.cos_le_one angle] : Real.cos angle - curvature * Real.sin angle ≤ 2)
        speed (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have closureEq := closure_Ioo topPos.ne
    rw [← closureEq]
    apply openLip.closure
    rw [closureEq]
    exact fun label mem => (chain label (extendHalf mem)).continuousAt.continuousWithinAt
  have plus (lo hi : ℝ) (hlo : lo ∈ Icc 0 topLabel) (hhi : hi ∈ Icc 0 topLabel) :
      dist (parallel height lo) (parallel height hi) ≤ 16 * dist lo hi := (positive height allowed).dist_le_mul lo hlo hi hhi
  have minus (lo hi : ℝ) (hlo : lo ∈ Icc (-topLabel) 0) (hhi : hi ∈ Icc (-topLabel) 0) :
      dist (parallel height lo) (parallel height hi) ≤ 16 * dist lo hi := by
    have flip {arg : ℝ} (mem : arg ∈ Icc (-topLabel) 0) : -arg ∈ Icc 0 topLabel :=
      ⟨neg_nonneg.mpr mem.2, neg_le_of_neg_le mem.1⟩
    have mirror (arg : ℝ) (mem : arg ∈ Icc (-topLabel) 0) : parallel height arg = reflectMap (parallel (-height) (-arg)) := by
      simpa only [neg_neg] using reflect_parallel chart (extendHalf (flip mem)) height
    rw [mirror lo hlo, mirror hi hhi, dist_eq_norm, ← map_sub, reflect_isometry, ← dist_eq_norm]
    simpa only [dist_neg_neg, NNReal.coe_ofNat] using
      (positive (-height) (negateHeight allowed)).dist_le_mul _ (flip hlo) _ (flip hhi)
  have ordered (lo hi : ℝ) (hlo : lo ∈ labels) (hhi : hi ∈ labels) (inc : lo ≤ hi) :
      dist (parallel height lo) (parallel height hi) ≤ 16 * dist lo hi := by
    rcases le_total hi 0 with hn | hp
    · exact minus lo hi ⟨hlo.1, inc.trans hn⟩ ⟨hhi.1, hn⟩
    rcases le_total 0 lo with nonneg | nonpos
    · exact plus lo hi ⟨nonneg, hlo.2⟩ ⟨hp, hhi.2⟩
    calc
      _ ≤ dist (parallel height lo) (parallel height 0) + dist (parallel height 0) (parallel height hi) := dist_triangle ..
      _ ≤ 16 * dist lo 0 + 16 * dist 0 hi := add_le_add (minus lo 0 ⟨hlo.1, nonpos⟩ ⟨by linarith, le_rfl⟩)
        (plus 0 hi ⟨le_rfl, topPos.le⟩ ⟨hp, hhi.2⟩)
      _ = _ := by rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg,
                    abs_of_nonpos nonpos, abs_of_nonneg hp, abs_of_nonpos (sub_nonpos.mpr inc)]; ring
  rcases le_total first second with inc | dec
  · exact ordered first second left right inc
  · simpa only [dist_comm] using ordered second first right left dec

end Cartan.FoldedSignedParallelSpeed

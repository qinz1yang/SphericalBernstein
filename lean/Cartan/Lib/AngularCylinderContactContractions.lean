import Cartan.Lib.AngularCylinderContactHessian

noncomputable section

open scoped ContDiff

namespace Cartan.AngularCylinder.Contact

variable {size : ℕ} {point direction : Point size} {field : Point size → ℝ}

private theorem mixed_difference (form : Point size →L[ℝ] Point size →L[ℝ] ℝ)
    (left right otherLeft otherRight : Point size) {firstCost secondCost : ℝ}
    (hfirst : |form (left - otherLeft) right| ≤ firstCost)
    (hsecond : |form otherLeft (right - otherRight)| ≤ secondCost) :
    |form left right - form otherLeft otherRight| ≤ firstCost + secondCost := by
  have he : form left right - form otherLeft otherRight =
      form (left - otherLeft) right + form otherLeft (right - otherRight) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]; ring
  rw [he]; exact (abs_add_le ..).trans (add_le_add hfirst hsecond)

private theorem diagonal_difference (form : Point size →L[ℝ] Point size →L[ℝ] ℝ) {cost : ℝ}
    {left right : Point size} (hl : IsTangent point left) (hr : IsTangent point right)
    (hlu : length left = 1) (hru : length right = 1)
    (hform : ∀ u v, IsTangent point u → IsTangent point v → |form u v| ≤ cost * length u * length v) :
    |form left left - form right right| ≤ 2 * cost * length (left - right) := by
  have hb := mixed_difference form left left right right (hform _ _ (sub_mem hl hr) hl)
    (hform _ _ hr (sub_mem hl hr))
  rw [hlu, hru] at hb
  linarith only [hb]

theorem hessian_diagonal_bound {left right : Point size} {curvature slope : ℝ}
    (hl : IsTangent point left) (hr : IsTangent point right) (hlu : length left = 1) (hru : length right = 1)
    (hgap : length (left - right) ≤ 2 * slope) (hK : 0 ≤ curvature) (hb : hessianBound field point curvature) :
    |hessian field point left left - hessian field point right right| ≤ 4 * curvature * slope := by
  have he := diagonal_difference (hessianMap field point) hl hr hlu hru
    (fun u v _ _ => (hessianMap_apply field point u v) ▸ hb u v)
  simp only [hessianMap_apply] at he
  calc
    _ ≤ _ := he
    _ ≤ 2 * curvature * (2 * slope) := by gcongr
    _ = _ := by ring

private theorem moving_slots_bound (form : Point size →L[ℝ] Point size →L[ℝ] ℝ)
    {left right leftRate rightRate : Point size} {cost : ℝ} (hr : length right = 1)
    (hb : ∀ u v, |form u v| ≤ cost * length u * length v) :
    |(form left leftRate + form leftRate left) - (form right rightRate + form rightRate right)| ≤
      2 * cost * (length (left - right) * length leftRate + length (leftRate - rightRate)) := by
  have h1 := mixed_difference form left leftRate right rightRate (hb _ _) (hb _ _)
  have h2 := mixed_difference form.flip left leftRate right rightRate (hb leftRate (left - right))
    (hb (leftRate - rightRate) right)
  simp only [ContinuousLinearMap.flip_apply] at h2
  rw [hr] at h1 h2
  calc
    _ = |(form left leftRate - form right rightRate) + (form leftRate left - form rightRate right)| := by
      congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add h1 h2)
    _ = _ := by ring

theorem contraction_derivative_bound {level : Point size → ℝ} {curvature thirdSize scale value : ℝ}
    (hf : ContDiffAt ℝ ∞ field point) (hx : inner ℝ point.2 point.2 = 1) (hd : IsTangent point direction)
    (hn0 : DifferentiableAt ℝ (unitNormal field) point) (hn : DifferentiableAt ℝ (unitNormal level) point)
    (hu0 : length (unitNormal field point) = 1) (hu : length (unitNormal level point) = 1)
    (hgap : length (unitNormal field point - unitNormal level point) ≤ 2 * length direction)
    (hparallel : length (normalVariation field point direction) ≤ curvature * length direction)
    (hchange : length (normalVariation level point direction - normalVariation field point direction) ≤
      2 * curvature * length direction ^ 2 + 2 * scale ^ 2 * |value| * length direction)
    (hK : 0 ≤ curvature) (hT : 0 ≤ thirdSize)
    (hb : hessianBound field point curvature) (ht : thirdBound field point thirdSize) :
    |fderiv ℝ (fun y => hessian field y (unitNormal field y) (unitNormal field y)) point direction -
      fderiv ℝ (fun y => hessian field y (unitNormal level y) (unitNormal level y)) point direction| ≤
      (4 * thirdSize + 8 * curvature ^ 2) * length direction ^ 2 +
      4 * curvature * scale ^ 2 * |value| * length direction := by
  let normal := unitNormal level point
  let parallel := unitNormal field point
  let rate := normalVariation level point direction
  let parallelRate := normalVariation field point direction
  let slope := length direction
  have hs : 0 ≤ slope := length_nonneg _
  let tensor := hessianMap field point
  let tensorDeriv := fderiv ℝ (hessianMap field) point direction
  have hjet : ∀ u v, IsTangent point u → IsTangent point v →
      |tensorDeriv u v| ≤ (thirdSize * slope) * length u * length v := by
    intro u v h1 h2
    rw [← third_eq_form hf hd]; exact ht _ _ _ h1 h2
  have hthird := diagonal_difference tensorDeriv (normal_mem hx field) (normal_mem hx level) hu0 hu hjet
  have h3 : |tensorDeriv parallel parallel - tensorDeriv normal normal| ≤ 4 * thirdSize * slope ^ 2 := calc
    _ ≤ _ := hthird
    _ ≤ 2 * (thirdSize * slope) * (2 * slope) := by gcongr
    _ = _ := by ring
  have hform : ∀ u v, |tensor u v| ≤ curvature * length u * length v := by
    intro u v; rw [hessianMap_apply]; exact hb _ _
  have hslots := moving_slots_bound tensor (left := parallel) (right := normal) (leftRate := parallelRate)
    (rightRate := rate) hu hform
  have hrev : length (parallelRate - rate) ≤ 2 * curvature * slope ^ 2 + 2 * scale ^ 2 * |value| * slope :=
    (length_sub_rev ..).le.trans hchange
  have h2 : |(tensor parallel parallelRate + tensor parallelRate parallel) -
      (tensor normal rate + tensor rate normal)| ≤ 8 * curvature ^ 2 * slope ^ 2 +
      4 * curvature * scale ^ 2 * |value| * slope := calc
    _ ≤ _ := hslots
    _ ≤ 2 * curvature * ((2 * slope) * (curvature * slope) +
        (2 * curvature * slope ^ 2 + 2 * scale ^ 2 * |value| * slope)) := by
      gcongr <;> first | exact hgap | exact hparallel | exact hrev | exact length_nonneg _
    _ = _ := by ring
  rw [normal_contraction_deriv hf hx hd hn0, normal_contraction_deriv hf hx hd hn]
  simp only [third_eq_form hf hd, ← hessianMap_apply]
  change |(_ + _ + tensorDeriv parallel parallel) - (_ + _ + tensorDeriv normal normal)| ≤ _
  calc
    _ = |((tensor parallel parallelRate + tensor parallelRate parallel) - (tensor normal rate + tensor rate normal)) +
        (tensorDeriv parallel parallel - tensorDeriv normal normal)| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add h2 h3)
    _ = _ := by dsimp only [slope]; ring

end Cartan.AngularCylinder.Contact

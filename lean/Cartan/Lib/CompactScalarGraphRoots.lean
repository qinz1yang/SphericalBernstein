import Mathlib

noncomputable section

open Set Filter Metric Topology Function
open scoped ContDiff

namespace Cartan.CompactScalarGraphRoots

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]

theorem uniform_neighborhood {Space Param : Type*} [TopologicalSpace Space] [PseudoMetricSpace Param]
    {compact : Set Space} (hc : IsCompact compact) {property : Space × Param → Prop} {center : Param}
    (localProperty : ∀ point ∈ compact, ∀ᶠ pair in 𝓝 (point, center), property pair) :
    ∃ region : Set Space, IsOpen region ∧ compact ⊆ region ∧ ∃ radius > (0 : ℝ),
      ∀ point ∈ region, ∀ param, dist param center < radius → property (point, param) := by
  obtain ⟨region, params, opened, openParams, contains, centerIn, product⟩ :=
    generalized_tube_lemma hc (isCompact_singleton (x := center)) isOpen_interior (n := interior {pair | property pair}) (by
      rintro ⟨point, param⟩ ⟨inside, rfl : param = center⟩
      exact mem_interior_iff_mem_nhds.mpr (localProperty point inside))
  obtain ⟨radius, positive, small⟩ := Metric.mem_nhds_iff.mp (openParams.mem_nhds (centerIn (mem_singleton center)))
  exact ⟨region, opened, contains, radius, positive, fun _ member _ near => interior_subset (product ⟨member, small near⟩)⟩

theorem bracket {field : ℝ → ℝ} {center width : ℝ} (positive : 0 < width)
    (small : |field center| < width / 2)
    (regular : ∀ value, |value - center| ≤ width → DifferentiableAt ℝ field value ∧ 1 / 2 ≤ deriv field value) :
    ∃ root, |root - center| < width ∧ field root = 0 ∧
      ∀ other, |other - center| ≤ width → field other = 0 → other = root := by
  let segment := Icc (center - width) (center + width)
  have inSeg (value : ℝ) : value ∈ segment ↔ |value - center| ≤ width := by
    change _ ∧ _ ↔ _
    rw [abs_le]; constructor <;> rintro ⟨left, right⟩ <;> constructor <;> linarith
  have hc : ContinuousOn field segment := fun value member =>
    (regular value ((inSeg value).mp member)).1.continuousAt.continuousWithinAt
  have rate := (convex_Icc (center - width) (center + width)).mul_sub_le_image_sub_of_le_deriv hc
    (fun value member => (regular value ((inSeg value).mp (interior_subset member))).1.differentiableWithinAt)
    (fun value member => (regular value ((inSeg value).mp (interior_subset member))).2)
  have interval : center - width ≤ center + width := by linarith
  have start := left_mem_Icc.mpr interval
  have stop := right_mem_Icc.mpr interval
  have mid : center ∈ segment := (inSeg center).mpr (by simpa using positive.le)
  obtain ⟨below, above⟩ := abs_lt.mp small
  have neg : field (center - width) < 0 := by linarith [rate _ start _ mid (by linarith)]
  have pos : 0 < field (center + width) := by linarith [rate _ mid _ stop (by linarith)]
  obtain ⟨root, inside, zero⟩ := intermediate_value_Icc interval hc ⟨neg.le, pos.le⟩
  have bounds : center - width < root ∧ root < center + width :=
    ⟨lt_of_le_of_ne inside.1 (fun eqn => neg.ne (eqn ▸ zero)),
      lt_of_le_of_ne inside.2 (fun eqn => pos.ne' (eqn ▸ zero))⟩
  refine ⟨root, abs_lt.mpr ⟨by linarith [bounds.1], by linarith [bounds.2]⟩, zero, ?_⟩
  intro other near vanishes
  have mem := (inSeg other).mpr near
  rcases le_total other root with left | right
  · linarith [rate _ mem _ inside left]
  · linarith [rate _ inside _ mem right]

def rootJet (linear : Base × ℝ →L[ℝ] ℝ) : Base →L[ℝ] ℝ :=
  -(linear (0, 1))⁻¹ • linear.comp (ContinuousLinearMap.inl ℝ Base ℝ)

theorem rootJet_continuous {linear : Base × ℝ →L[ℝ] ℝ} (nonzero : linear (0, 1) ≠ 0) :
    ContinuousAt rootJet linear := by
  unfold rootJet
  exact ((continuousAt_id.clm_apply continuousAt_const).inv₀ nonzero).neg.smul
    (continuousAt_id.clm_comp continuousAt_const)

theorem rootJet_eq {field : Base × ℝ → ℝ} {height : Base → ℝ} {point : Base}
    (smooth : DifferentiableAt ℝ field (point, height point)) (hs : DifferentiableAt ℝ height point)
    (zero : ∀ᶠ other in 𝓝 point, field (other, height other) = 0)
    (nonzero : fderiv ℝ field (point, height point) (0, 1) ≠ 0) :
    rootJet (fderiv ℝ field (point, height point)) = fderiv ℝ height point := by
  let linear := fderiv ℝ field (point, height point)
  have hd := smooth.hasFDerivAt.comp point ((hasFDerivAt_id point).prodMk hs.hasFDerivAt)
  have equal := hd.unique ((hasFDerivAt_const (0 : ℝ) point).congr_of_eventuallyEq zero)
  ext velocity
  have applied := congrArg (fun op : Base →L[ℝ] ℝ => op velocity) equal
  change linear (velocity, fderiv ℝ height point velocity) = 0 at applied
  rw [show (velocity, fderiv ℝ height point velocity) =
    (velocity, (0 : ℝ)) + fderiv ℝ height point velocity • (0, (1 : ℝ)) by simp,
    map_add, map_smul, smul_eq_mul] at applied
  change -(linear (0, 1))⁻¹ * linear (velocity, 0) = _
  change linear (0, 1) ≠ 0 at nonzero
  field_simp [nonzero]
  linarith only [applied]

theorem smooth_chosen_root [CompleteSpace Base] {region : Set Base} (opened : IsOpen region) {field : Base × ℝ → ℝ}
    {center root : Base → ℝ} {width : ℝ} (centerCont : ContinuousOn center region)
    (branch : ∀ point ∈ region, |root point - center point| < width ∧ field (point, root point) = 0 ∧
      ∀ other, |other - center point| ≤ width → field (point, other) = 0 → other = root point)
    {point : Base} (inside : point ∈ region) (hs : ContDiffAt ℝ ∞ field (point, root point))
    (nonzero : fderiv ℝ field (point, root point) (0, 1) ≠ 0) : ContDiffAt ℝ ∞ root point := by
  let partialMap := fderiv ℝ field (point, root point) ∘L ContinuousLinearMap.inr ℝ Base ℝ
  have along : HasFDerivAt (fun value => field (point, value)) partialMap (root point) :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..)
  have nz : deriv (fun value => field (point, value)) (root point) ≠ 0 := by
    rw [along.hasDerivAt.deriv]; exact nonzero
  have inv : partialMap.IsInvertible := ⟨_, (along.differentiableAt.hasDerivAt.hasFDerivAt_equiv nz).unique along⟩
  let localRoot := hs.implicitFunction (by simp) inv
  have atPoint : localRoot point = root point := hs.implicitFunction_apply_self (by simp) inv
  have reg : ContDiffAt ℝ ∞ localRoot point := hs.contDiffAt_implicitFunction (by simp) inv
  have graphLim : Tendsto (fun other => (other, localRoot other)) (𝓝 point) (𝓝 (point, root point)) :=
    atPoint ▸ (continuousAt_id.prodMk reg.continuousAt).tendsto
  have close : ∀ᶠ other in 𝓝 point, |localRoot other - center other| < width :=
    (reg.continuousAt.sub (centerCont.continuousAt (opened.mem_nhds inside))).abs.eventually_lt_const
      (by change |localRoot point - center point| < width; rw [atPoint]; exact (branch point inside).1)
  apply reg.congr_of_eventuallyEq
  filter_upwards [opened.mem_nhds inside, close,
    graphLim.eventually (hs.eventually_apply_eq_iff_implicitFunction (by simp) inv)] with other mem small same
  exact ((branch other mem).2.2 _ small.le ((same.mpr rfl).trans (branch point inside).2.1)).symm

end Cartan.CompactScalarGraphRoots

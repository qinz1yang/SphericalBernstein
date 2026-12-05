import Mathlib

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.BindingSheetUniformJets

variable {Base Middle Target : Type*}
  [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Middle] [NormedSpace ℝ Middle]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target]

structure UniformOn (family : ℕ → Base → Target) (domain : Set Base) : Prop where
  smooth : ∀ index, ContDiffOn ℝ ∞ (family index) domain
  bounds : ∀ order : ℕ, ∃ bound : ℝ, ∀ index, ∀ point ∈ domain,
    ‖iteratedFDeriv ℝ order (family index) point‖ ≤ bound

theorem fixed {field : Base → Target} {domain compactSet : Set Base}
    (compact : IsCompact compactSet) (inside : domain ⊆ compactSet)
    (regular : ∀ point ∈ compactSet, ContDiffAt ℝ ∞ field point) :
    UniformOn (fun _ => field) domain := by
  refine ⟨fun _ point member => (regular point (inside member)).contDiffWithinAt, ?_⟩
  intro order
  have continuous : ContinuousOn (fun point => ‖iteratedFDeriv ℝ order field point‖) compactSet :=
    fun point member => ((regular point member).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨bound, upper⟩ := compact.bddAbove_image continuous
  exact ⟨bound, fun _ point member => upper (mem_image_of_mem _ (inside member))⟩

private theorem finiteBound (constants : ℕ → ℝ) (order : ℕ) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∀ degree ≤ order, constants degree ≤ bound := by
  induction order with
  | zero =>
    refine ⟨max 1 (constants 0), le_max_left .., ?_⟩
    intro degree limit
    obtain rfl : degree = 0 := by omega
    exact le_max_right ..
  | succ order previous =>
    obtain ⟨bound, one, upper⟩ := previous
    refine ⟨max bound (constants (order + 1)), one.trans (le_max_left ..), ?_⟩
    intro degree limit
    rcases Nat.lt_or_eq_of_le limit with less | rfl
    · exact (upper degree (by omega)).trans (le_max_left ..)
    · exact le_max_right ..

theorem UniformOn.comp {outer : ℕ → Middle → Target} {inner : ℕ → Base → Middle}
    {domain : Set Base} {image : Set Middle} (outerReg : UniformOn outer image)
    (innerReg : UniformOn inner domain) (domainOpen : IsOpen domain) (imageOpen : IsOpen image)
    (maps : ∀ index, MapsTo (inner index) domain image) :
    UniformOn (fun index => outer index ∘ inner index) domain := by
  refine ⟨fun index => (outerReg.smooth index).comp (innerReg.smooth index) (maps index), ?_⟩
  choose outerBounds outerEst using outerReg.bounds
  choose innerBounds innerEst using innerReg.bounds
  intro order
  obtain ⟨outerBound, _, outerAll⟩ := finiteBound outerBounds order
  obtain ⟨innerBound, one, innerAll⟩ := finiteBound innerBounds order
  refine ⟨(order.factorial : ℝ) * outerBound * innerBound ^ order, ?_⟩
  intro index point member
  rw [← iteratedFDerivWithin_of_isOpen order domainOpen member]
  apply norm_iteratedFDerivWithin_comp_le (outerReg.smooth index) (innerReg.smooth index)
    (by simp) imageOpen.uniqueDiffOn domainOpen.uniqueDiffOn (maps index) member
  · intro degree limit
    rw [iteratedFDerivWithin_of_isOpen degree imageOpen (maps index member)]
    exact (outerEst degree index _ (maps index member)).trans (outerAll degree limit)
  · intro degree positive limit
    rw [iteratedFDerivWithin_of_isOpen degree domainOpen member]
    exact (innerEst degree index point member).trans <| (innerAll degree limit).trans
      (le_self_pow₀ one (by omega))

theorem UniformOn.pair {left : ℕ → Base → Middle} {right : ℕ → Base → Target}
    {domain : Set Base} (leftReg : UniformOn left domain) (rightReg : UniformOn right domain)
    (opened : IsOpen domain) : UniformOn (fun index point => (left index point, right index point)) domain := by
  refine ⟨fun index => (leftReg.smooth index).prodMk (rightReg.smooth index), ?_⟩
  intro order
  obtain ⟨first, leftEst⟩ := leftReg.bounds order
  obtain ⟨second, rightEst⟩ := rightReg.bounds order
  refine ⟨max first second, ?_⟩
  intro index point member
  rw [iteratedFDeriv_prodMk ((leftReg.smooth index).contDiffAt (opened.mem_nhds member))
    ((rightReg.smooth index).contDiffAt (opened.mem_nhds member)) (by simp),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (leftEst index point member) (rightEst index point member)

end Cartan.BindingSheetUniformJets

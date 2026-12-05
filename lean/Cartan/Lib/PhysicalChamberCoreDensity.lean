import Cartan.Lib.PhysicalChamberCoreCutoffs
import Cartan.Lib.PhysicalSeamApproximation

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Cartan.PhysicalChamberCoreDensity

open PhysicalTrialQuadrature PhysicalTrialEnergyComparison PhysicalChamberForms
open PhysicalDistanceHomotopy PhysicalChamberCoreCutoffs

structure Approximation (dim : ℕ) (field : ℝ × ℝ → ℝ) where
  testsAt : ℕ → tests
  smooth : ∀ index, ContDiff ℝ ∞ (testsAt index).val
  values : ∀ point ∈ chamber, Tendsto (fun index => (testsAt index).val point) atTop (𝓝 (field point))
  jets : ∀ point ∈ chamber, ∀ axis, Tendsto (fun index => jet (testsAt index).val point axis)
    atTop (𝓝 (jet field point axis))
  majorant : ℝ × ℝ → ℝ
  integrable : Integrable majorant rectangle
  bound : ∀ index point, point ∈ chamber → sourceEnergy dim (testsAt index).val point ≤ majorant point

theorem signed_density {dim : ℕ} [NeZero dim] (dim_ge : 2 ≤ dim) {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    {height : Height dim} (signed : SignedC2 dim center height) :
    Nonempty (Approximation dim (Function.uncurry (sectionHeight dim center height))) := by
  obtain ⟨family, bound, props, limits⟩ := PhysicalSeamApproximation.signed_approximants tube signed
  obtain ⟨major, integralBound, estimate⟩ := cut_majorant dim_ge bound
  refine ⟨⟨fun index => ⟨_, cut_mem (props index).1 index⟩, fun index => cut_smooth (props index).1 index,
    ?_, ?_, major, integralBound, fun index => estimate _ (props index).1 (props index).2.1 (props index).2.2 index⟩⟩
  · intro point member
    exact (limits point member).1.congr' <| (cut_eventually family member).mono fun _ agree => agree.self_of_nhds.symm
  · intro point member axis
    let dir : ℝ × ℝ := if axis = 0 then (1, 0) else (0, 1)
    have regular : DifferentiableAt ℝ (Function.uncurry (sectionHeight dim center height)) point :=
      (signed.regular.differentiable (by decide) _).comp point (((Polar.contDiff_sectionPoint dim).differentiable
        (by decide) _).comp point ((PhysicalSectionRealization.section_contDiffAt tube member).differentiableAt (by decide)))
    have lim := ((ContinuousLinearMap.apply ℝ ℝ dir).continuous.tendsto _).comp (limits point member).2
    rw [jet_eq regular axis]
    apply lim.congr'
    filter_upwards [cut_eventually family member] with index agree
    rw [PhysicalTrialCoreFunctions.equal_jet agree, jet_eq ((props index).1.differentiable (by decide) _) axis]
    rfl

set_option maxHeartbeats 1500000 in
theorem mixed_convergence {dim : ℕ} (dim_ge : 2 ≤ dim) {center : PhysicalCenter}
    (bounds : ChamberBounds dim center) (coeff offset : ℝ) {first second : ℝ × ℝ → ℝ}
    (left : Approximation dim first) (right : Approximation dim second) :
    let sample := fun index => pair dim center coeff offset (left.testsAt index).val (right.testsAt index).val
    let target := pair dim center coeff offset first second
    (∀ index, Integrable (sample index) rectangle) ∧ Integrable target rectangle ∧
      Tendsto (fun index => integral (sample index)) atTop (𝓝 (integral target)) := by
  intro sample target
  obtain ⟨factor, nonnegative, estimate⟩ := pair_le_source dim_ge bounds coeff offset
  let major := fun point => factor * (left.majorant point + right.majorant point)
  have intMajor : Integrable major rectangle := (left.integrable.add right.integrable).const_mul _
  have bound (index : ℕ) : ∀ᵐ point ∂rectangle, ‖sample index point‖ ≤ major point := by
    filter_upwards [ae_interior] with point member
    exact (estimate _ _ point member).trans (mul_le_mul_of_nonneg_left
      (add_le_add (left.bound _ _ member) (right.bound _ _ member)) nonnegative)
  have measurable (index : ℕ) : AEStronglyMeasurable (sample index) rectangle :=
    pair_measurable bounds _ _ (left.smooth index) (right.smooth index)
  have lim : ∀ᵐ point ∂rectangle, Tendsto (fun index => sample index point) atTop (𝓝 (target point)) := by
    filter_upwards [ae_interior] with point member
    let geom := geometry dim center point.1 point.2
    let eval := fun data : (Coords 2 × ℝ) × (Coords 2 × ℝ) => geom.density *
      (data.1.1 ⬝ᵥ geom.metric⁻¹.mulVec data.2.1 - (coeff * geom.potential + offset) * data.1.2 * data.2.2)
    have cont : Continuous eval := by
      unfold eval
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      fun_prop
    have lj : Tendsto (fun index => jet (left.testsAt index).val point) atTop (𝓝 (jet first point)) :=
      tendsto_pi_nhds.mpr (left.jets point member)
    have rj : Tendsto (fun index => jet (right.testsAt index).val point) atTop (𝓝 (jet second point)) :=
      tendsto_pi_nhds.mpr (right.jets point member)
    change Tendsto (fun index => eval ((jet (left.testsAt index).val point, (left.testsAt index).val point),
      (jet (right.testsAt index).val point, (right.testsAt index).val point))) atTop
      (𝓝 (eval ((jet first point, first point), (jet second point, second point))))
    exact (cont.tendsto _).comp ((lj.prodMk_nhds (left.values point member)).prodMk_nhds
      (rj.prodMk_nhds (right.values point member)))
  refine ⟨fun index => intMajor.mono' (measurable index) (bound index),
    intMajor.mono' (aestronglyMeasurable_of_tendsto_ae atTop measurable lim) ?_,
    tendsto_integral_of_dominated_convergence major measurable intMajor bound lim⟩
  filter_upwards [lim, ae_all_iff.mpr bound] with point limit bounded
  exact le_of_tendsto' limit.norm bounded

end Cartan.PhysicalChamberCoreDensity

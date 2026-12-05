import Cartan.Spec.folded_axial_support_trace_test
import Cartan.Spec.cartan_folded_smoothed_slice_buffer
import Cartan.Spec.folded_axial_focal_reflected_height_jet
import Cartan.Spec.folded_axial_focal_area_factorization
import Cartan.Spec.axial_focal_regular_euler_change_of_variables
import Cartan.Spec.polar_face_euler_continuity
import Cartan.Spec.polar_face_euler_signed_contact_order

namespace Cartan.Glue

open Set Filter AxialFocalWeightedEuler FoldedAxialBarrierContact
open AxialFocalWeightedEuler renaming coordinates → faceCoordinates
open scoped Topology

private theorem folded_back {site : Plane} (inside : site ∈ sites) : fold (faceCoordinates site) = site := by
  have radial := inside.1.1
  have angular : 0 ≤ wall - site.2 := sub_nonneg.mpr inside.2.2
  exact Prod.ext (abs_of_nonneg radial) (by simp [fold, faceCoordinates, abs_of_nonneg angular])

private theorem reflected_even (value : Plane → ℝ) : EvenAxes (reflected value) := by
  constructor <;> intro radial angular <;> simp [reflected, fold]

private theorem folded_support_max {value : Plane → ℝ} {amp : ℝ} {site : Plane}
    (support : Supports value amp site) :
    IsLocalMax (fun point => amp * (reflected value point - reflected (barrier amp) point))
      (faceCoordinates site) := by
  have inside : site ∈ sites := ⟨support.1, support.2.1⟩
  have back := folded_back inside
  have foldContinuous : Continuous fold := continuous_fst.abs.prodMk (continuous_const.sub continuous_snd.abs)
  have radial : |(faceCoordinates site).1| < 3 / 8 := by
    simpa [faceCoordinates, abs_of_nonneg inside.1.1] using inside.1.2
  have label : 0 < (fold (faceCoordinates site)).2 := by rw [back]; exact inside.2.1
  have nearRadius := (continuous_fst.abs.continuousAt (x := faceCoordinates site)).eventually_lt
    (continuousAt_const (y := 3 / 8)) radial
  have nearLabel := (continuousAt_const (y := (0 : ℝ))).eventually_lt
    (continuous_snd.comp foldContinuous).continuousAt label
  filter_upwards [nearRadius, nearLabel] with point below above
  have member : fold point ∈ collar :=
    ⟨⟨abs_nonneg _, below.le⟩, ⟨above.le, sub_le_self _ (abs_nonneg _)⟩⟩
  change amp * (value (fold point) - amp * profile (fold point).1) ≤
    amp * (value (fold (faceCoordinates site)) - amp * profile (fold (faceCoordinates site)).1)
  simpa only [back, support.2.2.1, sub_self, mul_zero] using
    (show amp * (value (fold point) - amp * profile (fold point).1) ≤ 0 from support.2.2.2 _ member)

private theorem trial_extends (amp : ℝ) : ExtendsHeight (trial amp) (barrier amp) := by
  refine ⟨?_, fun _ _ _ => rfl⟩
  unfold barrier profile
  fun_prop

private theorem trial_jet (amp : ℝ) (point : Plane) : ContDiffAt ℝ 2 (reflected (barrier amp)) point := by
  change ContDiffAt ℝ 2 (fun arg : Plane => amp * (1 - 4 * |arg.1| ^ 2)) point
  simp only [sq_abs]
  fun_prop

private theorem regular_steps {site : Plane} (inside : site ∈ sites) {slack : ℝ} (positive : 0 < slack) :
    ∀ᶠ step in positiveSteps, regular (Real.log (site.1 + step)) (site.2 - step) ∧
      dist (Real.exp (Real.log (site.1 + step)), site.2 - step) site < slack := by
  have radiusRoom : 0 < 3 / 8 - site.1 := sub_pos.mpr inside.1.2
  have small {bound : ℝ} (pos : 0 < bound) : ∀ᶠ step : ℝ in 𝓝[>] 0, step < bound :=
    Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds pos)
  filter_upwards [self_mem_nhdsWithin, small radiusRoom, small inside.2.1, small positive] with step pos hr hz hs
  have stepPos : 0 < step := pos
  have coordPos := add_pos_of_nonneg_of_pos inside.1.1 stepPos
  rw [regular, Real.exp_log coordPos]
  refine ⟨⟨by linarith, sub_pos.mpr hz, lt_of_lt_of_le (sub_lt_self _ stepPos) inside.2.2⟩, ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simpa only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_pos stepPos, max_self] using hs

theorem folded_axial_support_trace_test :
    Cartan.Spec.cartan_folded_smoothed_slice_buffer →
    Cartan.Spec.folded_axial_focal_reflected_height_jet →
    Cartan.Spec.folded_axial_focal_area_factorization →
    Cartan.Spec.axial_focal_regular_euler_change_of_variables →
    Cartan.Spec.polar_face_euler_continuity →
    Cartan.Spec.polar_face_euler_signed_contact_order →
    Cartan.Spec.folded_axial_support_trace_test := by
  intro buffers jets densities coordinateLaw continuity orderLaw moving dim dimBound
  dsimp only
  intro tube _
  obtain ⟨cutoff, cutoffPos, prepare⟩ := buffers moving dim dimBound tube
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready
  let param := SharpContinuation.parameter dim
  have caps : FoldedCenterPreparation.SmoothCapRows (Folded.fittedRows moving param) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have buffer := prepare rows caps (fun band => (ready.1 band).2.2)
  intro time timeBound map height solution closed value extendsValue amp site nonzero ampBound support slack slackPos
  have inside : site ∈ sites := ⟨support.1, support.2.1⟩
  let base := faceCoordinates site
  let left := reflected value
  let right := reflected (barrier amp)
  have leftJet := jets moving dim dimBound tube rows caps buffer force time timeBound map height solution closed
    value extendsValue site inside
  have rightJet := trial_jet amp base
  obtain ⟨domain, domainOpen, member, density, mass, regularity, factors⟩ :=
    densities moving dim dimBound tube rows caps buffer site inside
  have back := folded_back inside
  have same : left base = right base := by simpa [left, right, base, reflected, back, barrier] using support.2.2.1
  have ampSmall : |amp| < width := ampBound.trans_lt (by norm_num [width])
  have profileBound : |profile site.1| ≤ 1 := by
    rw [abs_le]; unfold profile
    constructor <;> nlinarith [sq_nonneg site.1, inside.1.1, inside.1.2,
      mul_nonneg (sub_nonneg.mpr inside.1.2.le) (show 0 ≤ 3 / 8 + site.1 by linarith [inside.1.1])]
  have size : |barrier amp site| < width := by
    unfold barrier; rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg amp) profileBound).trans_lt ampSmall
  have rightSize : |right base| < width := by simpa [right, base, reflected, back] using size
  have leftSize : |left base| < width := same.symm ▸ rightSize
  have valueSize : |value site| < width := by simpa [left, base, reflected, back] using leftSize
  let operator := faceEuler (dim - 1) density mass
  have atContact : amp * (operator left base - operator right base) ≤ 0 :=
    orderLaw _ _ _ _ _ _ _ _ domainOpen member regularity (reflected_even _) (reflected_even _) leftJet
      rightJet same leftSize (abs_pos.mp nonzero) (folded_support_max support)
  have leftCont := continuity (dim - 1) domain density mass left base domainOpen member regularity
    (reflected_even _) leftJet leftSize
  have rightCont := continuity (dim - 1) domain density mass right base domainOpen member regularity
    (reflected_even _) rightJet rightSize
  have near : ContinuousAt (fun point => amp * (operator left point - operator right point)) base :=
    continuousAt_const.mul (leftCont.sub rightCont)
  have tend : Tendsto (inward site) positiveSteps (𝓝 base) := by
    have full : Continuous (inward site) :=
      (continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id)
    have atZero : inward site 0 = base := by simp [inward, base, faceCoordinates]
    rw [← atZero]
    exact full.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have approx := (near.tendsto.comp tend).eventually (gt_mem_nhds (atContact.trans_lt slackPos))
  have leftEq := coordinateLaw _ _ _ _ _ _ domainOpen regularity factors site inside member height value
    extendsValue leftJet valueSize
  have rightEq := coordinateLaw _ _ _ _ _ _ domainOpen regularity factors site inside member (trial amp) (barrier amp)
    (trial_extends amp) rightJet size
  letI : NeBot positiveSteps := inferInstanceAs (NeBot (𝓝[>] (0 : ℝ)))
  obtain ⟨step, hleft, hright, bound, regularPt, distance⟩ :=
    (leftEq.and (rightEq.and (approx.and (regular_steps inside slackPos)))).exists
  refine ⟨_, _, regularPt, distance, ?_⟩
  rw [hleft, hright]
  exact bound

end Cartan.Glue

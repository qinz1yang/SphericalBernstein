import Cartan.Spec.folded_sharp_bracketing_slices
import Cartan.Lib.FoldedBracketingAngular
import Cartan.Lib.FoldedBracketingDensity
import Cartan.Lib.FoldedBracketingRadial
import Cartan.Proof.angular_energy_bracketing_slices
import Cartan.Proof.angular_seam_slice_height
import Cartan.Proof.radial_strip_buffer_weight_drift

noncomputable section

open Set Real MeasureTheory
open scoped ContDiff

namespace Cartan.Proof

open AngularCylinder SharpContinuation Folded MovingWindowForms CylinderTailWeight
open FoldedBracketingAngular FoldedBracketingDensity FoldedBracketingRadial FoldedBracketingCoefficients

private theorem log_regular {param time : ℝ} (hp : 0 < param) (ht : 0 < radialVariable param time) :
    ContDiffAt ℝ 1 (toLog param) time := by
  have reg : ContDiff ℝ 1 (radialVariable param) := by
    change ContDiff ℝ 1 (fun time => if param = 0 then exp time else √param * sinh time)
    simp only [ite_eq_right hp.ne']; fun_prop
  exact reg.contDiffAt.log ht.ne'

private theorem slice_energy_nonnegative (field : ℝ × ℝ → ℝ) (time : ℝ) : 0 ≤ chamberSliceEnergy field time := by
  apply setIntegral_nonneg (show MeasurableSet angularChamber from measurableSet_Icc)
  intro label hl
  apply mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (cos_nonneg_of_mem_Icc ⟨?_,?_⟩)) <;>
    change 0 ≤ label ∧ label ≤ π / 6 at hl <;> linarith [hl.1,hl.2,pi_pos]

set_option maxHeartbeats 900000 in
private theorem profile_budget {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ}
    (hp : 0 < param) (small : param ≤ 1) (geometry : Bounds param sectionMap)
    (smooth : ChamberSmooth height) (jet : ClosedJet param sectionMap height) :
    angularEnergy param (101 / 10) (profile (toLog param) height) ≤ energySq param sectionMap height := by
  let field := profile (toLog param) height
  let divisor : ℝ := 101 / 10
  have hd : 0 < divisor := by norm_num [divisor]
  have slice (logq : ℝ) : chamberSliceEnergy field (toTime param logq) ≤ divisor * sliceIntegral param sectionMap height logq := by
    have rpos : 0 < radialVariable param (toTime param logq) := by rw [radius_time hp]; exact exp_pos _
    have upper := slice_energy_le smooth (log_regular hp rpos) (fun label => divisor * density param sectionMap height logq label)
      (continuousOn_const.mul (section_cont hp geometry smooth logq))
      ((section_integrable hp geometry smooth jet logq).const_mul divisor)
      (fun label hl => mul_nonneg hd.le (density_bounds geometry jet logq hl).1)
      (fun label hl => by rw [log_time hp]; exact (density_bounds geometry jet logq hl).2.2)
    rwa [intervalIntegral.integral_const_mul, interval_eq] at upper
  have integrable := total_integrable hp geometry smooth jet (mass_integrable hp small)
  change (∫ time in timeStrip param (1 / 3) 12, radialWeight param time / divisor * chamberSliceEnergy field time) ≤ _
  rw [integral_buffer hp, energy_eq]
  let domain := Icc (log (1 / 3)) (log 12)
  apply le_trans (b := ∫ logq in domain, radialMass param logq * sliceIntegral param sectionMap height logq)
  · apply setIntegral_mono_of_nonneg _ _ integrable.integrableOn
    · intro logq _
      rw [weight_time hp]
      exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (rate_ge_one hp.le logq)))
        (mul_nonneg (div_nonneg (weight_pos hp.le logq).le hd.le) (slice_energy_nonnegative _ _))
    · intro logq _
      rw [weight_time hp]
      calc
        _ = radialMass param logq / divisor * chamberSliceEnergy field (toTime param logq) := by unfold radialMass; ring
        _ ≤ radialMass param logq / divisor * (divisor * sliceIntegral param sectionMap height logq) :=
          mul_le_mul_of_nonneg_left (slice logq) (div_nonneg (mass_nonneg hp.le logq) hd.le)
        _ = _ := by field_simp
  · exact setIntegral_le_integral integrable (Filter.Eventually.of_forall fun logq =>
      mul_nonneg (mass_nonneg hp.le logq) (slice_nonneg geometry jet logq))

set_option maxHeartbeats 1000000 in
theorem folded_sharp_bracketing_slices : Cartan.Spec.folded_sharp_bracketing_slices := by
  intro moving dim dimension
  let param := parameter dim
  obtain ⟨hp, small⟩ := parameters dimension
  dsimp only
  intro tube cylinder
  obtain ⟨cutoff,positive,good⟩ := fine dimension tube cylinder
  refine ⟨cutoff,positive,?_⟩
  intro rows force prepared tau _ sphereMap height solution jet energy
  let sectionMap := roundSection moving rows
  have geometry : Bounds param sectionMap := good rows force prepared
  let field := profile (toLog param) height
  let energyCap : ℝ := 94 / 10 ^ 15
  let amplitude := 18750 * energyCap
  let width : ℝ := 1 / 128
  have smooth := solution.smoothHeight
  have budget : angularEnergy param (101 / 10) field ≤ energyCap ^ 2 := (profile_budget hp small geometry smooth jet).trans energy
  obtain ⟨compact,weightCont,floorBound,buffer⟩ := radial_strip_buffer_weight_drift param ⟨hp.le,small⟩
  let strip := timeStrip param (1 / 3) 12
  have radPos {time : ℝ} (ht : time ∈ strip) : 0 < radialVariable param time := lt_of_lt_of_le (by norm_num) ht.1
  have regular (time : ℝ) (ht : time ∈ strip) (angle : ℝ) (ha : angle ∈ angularChamber) :
      ContDiffAt ℝ 1 field (time,angle) := profile_regular smooth (log_regular hp (radPos ht)) ha
  have included {angle : ℝ} (ha : angle ∈ angularChamber) : angle ∈ SharpContinuation.labels :=
    ⟨by linarith [ha.1,pi_pos],ha.2⟩
  have seam (logq : ℝ) : height logq 0 = 0 := by
    have odd := solution.odd logq 0 (included zero_mem)
    rw [neg_zero] at odd; linarith
  have angleBound {time : ℝ} (ht : time ∈ strip)
      (low : chamberSliceEnergy field time ≤ (2 ^ 18 * (101 / 10) / width) * energyCap ^ 2) :
      ∀ angle ∈ SharpContinuation.labels, |height (toLog param time) angle| ≤ 3526 / 10 ^ 12 := by
    let logq := toLog param time
    have derivBound (angle : ℝ) (ha : angle ∈ chamber) : |derivAxis 1 height logq angle| ≤ 2 :=
      partial_bound geometry jet logq ha
    have contracted := angular_seam_slice_height field time amplitude (by norm_num [amplitude,energyCap])
      (regular time ht) (by simp [field,profile]) (fun angle ha => by
        change |fderiv ℝ (profile (toLog param) height) (time,angle) (0,1)| ≤ 2
        rw [profile_slope smooth (log_regular hp (radPos ht)) ha, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ factor)]
        exact (mul_le_mul_of_nonneg_left (derivBound _ (inward_mem ha)) (by norm_num : 0 ≤ factor)).trans (by norm_num))
      (low.trans (by norm_num [width,amplitude,energyCap]))
    have cont : ContinuousOn (height logq) angularChamber := solution.continuousHeight.comp
      (Continuous.prodMk_right logq).continuousOn (fun _ ha => ⟨mem_univ _,included ha⟩)
    have boundPos (angle : ℝ) (ha : angle ∈ angularChamber) : |height logq angle| ≤ 3526 / 10 ^ 12 := by
      have result := recover_height cont (fun angle ha => (height_deriv smooth logq ha).differentiableAt.differentiableWithinAt)
        (seam logq) derivBound contracted angle ha
      exact result.trans (by norm_num [amplitude,energyCap,offset])
    intro angle ha
    by_cases sign : 0 ≤ angle
    · exact boundPos angle ⟨sign,ha.2⟩
    · have negmem : -angle ∈ angularChamber := ⟨by linarith, by linarith [ha.1]⟩
      have other := boundPos (-angle) negmem
      rwa [solution.odd logq angle ha, abs_neg] at other
  intro logq hc
  let center := toTime param logq
  have hcenter : center ∈ timeStrip param (3 / 8) 11 := by
    change radialVariable param (toTime param logq) ∈ Icc _ _
    rwa [radius_time hp]
  have window := buffer center hcenter width (by norm_num [width]) (le_refl _)
  obtain ⟨left,hl,right,hr,energyLeft,energyRight⟩ := angular_energy_bracketing_slices param (101 / 10)
    energyCap center width field (by norm_num) (by norm_num [energyCap]) (by norm_num [width])
    compact weightCont (fun time ht => (floorBound time ht).1) window regular budget
  have leftIn := window (show left ∈ Icc (center-width) (center+width) from
    ⟨hl.1,hl.2.trans (le_add_of_nonneg_right (by norm_num [width]))⟩)
  have rightIn := window (show right ∈ Icc (center-width) (center+width) from
    ⟨(sub_le_self _ (by norm_num [width])).trans hr.1,hr.2⟩)
  refine ⟨toLog param left,toLog param right,?_,?_,fun angle ha =>
    ⟨angleBound leftIn energyLeft angle ha,angleBound rightIn energyRight angle ha⟩⟩
  · change toTime param (toLog param left) ∈ Icc (center-width) center
    rwa [time_log hp (radPos leftIn)]
  · change toTime param (toLog param right) ∈ Icc center (center+width)
    rwa [time_log hp (radPos rightIn)]

end Cartan.Proof

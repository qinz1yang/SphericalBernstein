import Cartan.Lib.FoldedGateMixedEuler
import Cartan.Lib.FoldedGateTraceRayDerivative
import Cartan.Lib.CylinderGridFaceMeans

noncomputable section

open Filter Set Topology MeasureTheory Function
open scoped ContDiff

namespace Cartan.FoldedGateTracePairingReduction

open Folded SharpContinuation FoldedContactNormalVariation FoldedGateJacobiTesting FoldedGateTraceRayDerivative
open FoldedContactEulerTesting FoldedContactTestIntegral FoldedGateMixedEuler FoldedCenterPreparation

theorem uniqueDiff_gate {value limit : ℝ} (positive : 0 < limit) (closed : |value| ≤ limit) (speed : ℝ) :
    UniqueDiffWithinAt ℝ {amp : ℝ | |value + amp * speed| ≤ limit} 0 := by
  have bounds := abs_le.mp closed
  rcases lt_trichotomy 0 speed with forward | stationary | backward
  · let lo := (-limit - value) / speed
    let hi := (limit - value) / speed
    have width : lo < hi := (div_lt_div_iff_of_pos_right forward).mpr (by linarith)
    apply (uniqueDiffOn_Icc width 0 ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) forward.le,
      div_nonneg (by linarith) forward.le⟩).mono
    intro amp member
    change |value + amp * speed| ≤ limit
    have lower : -limit - value ≤ amp * speed := (div_le_iff₀ forward).mp member.1
    have upper : amp * speed ≤ limit - value := (le_div_iff₀ forward).mp member.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · subst speed
    simp [closed]
  · let lo := (limit - value) / speed
    let hi := (-limit - value) / speed
    have width : lo < hi := div_lt_div_of_neg_of_lt backward (by linarith)
    apply (uniqueDiffOn_Icc width 0 ⟨div_nonpos_of_nonneg_of_nonpos (by linarith) backward.le,
      div_nonneg_of_nonpos (by linarith) backward.le⟩).mono
    intro amp member
    change |value + amp * speed| ≤ limit
    have lower : -limit - value ≤ amp * speed := (le_div_iff_of_neg backward).mp member.2
    have upper : amp * speed ≤ limit - value := (div_le_iff_of_neg backward).mp member.1
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem reference_pos {param : ℝ} (positive : 0 < param) {points : Field (Vec 3)}
    (regular : FoldedChamberHessianFiber.Regular points) {site : Site} (inside : site ∈ strip) :
    0 < reference points param site := by
  have cosPos : 0 < Real.cos (3 * site.2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [inside.2.1, Real.pi_pos], by linarith [inside.2.2]⟩
  obtain ⟨_, lengthPos, gaps⟩ := regular.2 site.1 site.2 inside.2
  exact mul_pos (mul_pos (CylinderGridFaceMeans.mass_pos positive.le _) cosPos)
    (div_pos (mul_pos lengthPos (Finset.prod_pos (fun idx _ => gaps idx))) cosPos)

def SignedTraceLaw (dim : ℕ) (sectionMap : Field (Vec 4)) (orientation : ℝ) : Prop :=
  ∀ field : Field ℝ, ChamberSmooth field → ∀ site ∈ strip, |field site.1 site.2| ≤ 1 / 2^23 →
    contactTrace (sectionSlice sectionMap) (parameter dim) field site.1 site.2 = orientation *
      (parallelWeight (parameter dim) sectionMap site.1 site.2 (field site.1 site.2) * graphTrace dim sectionMap field site.1 site.2)

theorem eulerRate_eq {data : MovingData} {dim : ℕ} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    {rows : BandRows} (rowsReg : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    (regular : FoldedChamberHessianFiber.Regular (sectionSlice (roundSection data rows))) {orientation : ℝ}
    (calibration : SignedTraceLaw dim (roundSection data rows) orientation)
    {force : Vec (dim + 6) → ℝ} (forceReg : ContDiff ℝ ∞ force) {time : ℝ} {map : SphereMap dim} {height speed : Field ℝ}
    (solution : Solution dim (roundSection data rows) force time map height) (smooth : ChamberSmooth speed)
    {axis : Vec dim} (unit : ‖axis‖ = 1) {site : Site} (inside : site ∈ strip) (small : |height site.1 site.2| ≤ 1/2^23)
    (kernel : ∀ beta label, interior beta label → HasDerivAt (fun amp : ℝ => traceResidual dim (roundSection data rows)
      force time axis beta label (height + amp • speed)) 0 0) :
    let param := parameter dim
    let sectionMap := roundSection data rows
    eulerRate param sectionMap height speed site =
      -(reference (sectionSlice sectionMap) param site * orientation) * ((1 - time) *
        (deriv (rayError param sectionMap force axis site.1 site.2) (height site.1 site.2) * speed site.1 site.2)) := by
  intro param sectionMap
  let beta := sectionBeta sectionMap site.1 site.2
  let moved := fun amp : ℝ => height + amp • speed
  let ref := reference (sectionSlice sectionMap) param site
  let lag := lagrangian (sectionSlice sectionMap) param
  have opened := (isOpen_univ.prod isOpen_Ioo).mem_nhds inside
  have valid : site.2 ∈ labels := ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
  have physical := weighted_graphTrace_rate buffer forceReg solution speed unit site.1 site.2 inside.2
    (kernel beta site.2 ⟨(FoldedSquareInverse.sectionBeta_facts buffer _ valid).1, inside.2⟩)
  let feasible := {amp : ℝ | |height site.1 site.2 + amp * speed site.1 site.2| ≤ 1/2^23}
  have unique : UniqueDiffWithinAt ℝ feasible 0 := uniqueDiff_gate (by norm_num) small _
  have eqn (amp : ℝ) (good : amp ∈ feasible) : euler lag (moved amp) site = -(ref * orientation) *
      (parallelWeight param sectionMap site.1 site.2 (moved amp site.1 site.2) * graphTrace dim sectionMap (moved amp) site.1 site.2) := by
    have fits : |moved amp site.1 site.2| ≤ 1/2^23 := good
    have graphReg := affine_smooth solution.smoothHeight smooth amp
    have jets := lagrangian_regular positive tube rowsReg buffer graphReg inside (fits.trans (by norm_num))
    have contact := contactTrace_eq (graphReg.contDiffAt opened) jets
    have law := calibration _ graphReg site inside fits
    have nonzero := (reference_pos positive regular inside).ne'
    rw [contact] at law
    have eq := (div_eq_iff nonzero).mp law
    change -euler lag (moved amp) site = orientation * _ * ref at eq
    linear_combination -eq
  have base : (0 : ℝ) ∈ feasible := by simpa [feasible] using small
  have equal := (physical.const_mul (-(ref * orientation))).hasDerivWithinAt.congr eqn (eqn 0 base)
  have reg := euler_family_smooth inside solution.smoothHeight smooth
    (lagrangian_regular positive tube rowsReg buffer solution.smoothHeight inside (small.trans (by norm_num)))
  have diff := ((reg.comp (f := fun amp : ℝ => (amp,site)) 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasDerivAt
  exact (diff.hasDerivWithinAt.derivWithin unique).symm.trans (equal.derivWithin unique)

theorem chamber_congr {first second : Site → ℝ} (same : EqOn first second strip) : chamber first = chamber second := by
  apply integral_congr_ae
  filter_upwards [] with time
  simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 6), integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun label inside => same (x := (time,label)) ⟨trivial,inside⟩)

theorem chamber_const_mul (scale : ℝ) (field : Site → ℝ) :
    chamber (fun site => scale * field site) = scale * chamber field := by
  simp only [chamber, intervalIntegral.integral_const_mul, integral_const_mul]

theorem pairings_of_signed_trace {data : MovingData} {dim : ℕ} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    {rows : BandRows} (rowsReg : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    (regular : FoldedChamberHessianFiber.Regular (sectionSlice (roundSection data rows))) {orientation : ℝ} (sign : |orientation| = 1)
    (calibration : SignedTraceLaw dim (roundSection data rows) orientation)
    {force : Vec (dim + 6) → ℝ} (forceReg : ContDiff ℝ ∞ force) {time : ℝ} {map : SphereMap dim} {height speed : Field ℝ}
    (solution : Solution dim (roundSection data rows) force time map height) (jet : ClosedJet (parameter dim) (roundSection data rows) height)
    (smooth : ChamberSmooth speed) {axis : Vec dim} (unit : ‖axis‖ = 1)
    (kernel : ∀ beta label, interior beta label → HasDerivAt (fun amp : ℝ => traceResidual dim (roundSection data rows)
      force time axis beta label (height + amp • speed)) 0 0) (test : chamberTests) :
    |areaPairing (parameter dim) (roundSection data rows) height speed test| =
      |(1 - time) * volumePairing dim (roundSection data rows) force axis height speed test| := by
  let sectionMap := roundSection data rows
  let param := parameter dim
  let density := fun site : Site => timeWeight param site.1 / timeRate param site.1 * (3 * Real.cos (3 * site.2)) *
    (measureSlice (sectionSlice sectionMap) param site.1 site.2).jac *
    deriv (rayError param sectionMap force axis site.1 site.2) (height site.1 site.2) * speed site.1 site.2 * test.val site
  have volumeRep : volumePairing dim sectionMap force axis height speed test = chamber density := rfl
  have areaRep := areaPairing_eq positive tube rowsReg buffer solution.smoothHeight smooth jet.1 test
  have balance : areaPairing param sectionMap height speed test = -orientation * ((1-time) * chamber density) := by
    rw [areaRep, ← mul_assoc, ← chamber_const_mul]
    apply chamber_congr
    intro site inside
    have valid : site.2 ∈ labels := ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
    dsimp only
    rw [eulerRate_eq positive tube rowsReg buffer regular calibration forceReg solution smooth unit inside (jet.1 _ _ valid) kernel]
    dsimp only [density, reference, param, sectionMap]
    ring
  rw [volumeRep, balance, abs_mul, abs_neg, sign, one_mul]

end Cartan.FoldedGateTracePairingReduction

import Cartan.Lib.PhysicalDivergenceJets
import Cartan.Lib.CompactSchauderFieldBounds

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.BufferedGraphJetBounds

open DivergenceJets

variable {dim : ℕ}

def rectangle (dim : ℕ) (slopeBound : ℝ) : Set (Jet dim) :=
  closedBall 0 3 ×ˢ (Icc (-3 / 2) (3 / 2) ×ˢ closedBall 0 (slopeBound + 1))

theorem tube_subset {height : Space dim → ℝ} {slopeBound : ℝ}
    (values : ∀ base ∈ ball 0 3, |height base| ≤ 1)
    (slopes : ∀ base ∈ ball 0 3, ‖gradient height base‖ ≤ slopeBound) :
    jetTube (ball 0 3) height (1 / 4) ⊆ rectangle dim slopeBound := by
  rintro jet ⟨baseMem, near, nearMem, close⟩
  change max (dist jet.1 near) (max (dist jet.2.1 (height near))
    (dist jet.2.2 (gradient height near))) < 1 / 4 at close
  obtain ⟨_, valClose, slopeClose⟩ := (max_lt_iff.mp close).imp_right max_lt_iff.mp
  have valDist := dist_triangle jet.2.1 (height near) 0
  have slopeDist := dist_triangle jet.2.2 (gradient height near) 0
  simp only [dist_zero_right, Real.norm_eq_abs] at valDist slopeDist
  have valBound : |jet.2.1| ≤ 3 / 2 := by linarith [values near nearMem]
  refine ⟨ball_subset_closedBall baseMem, by simpa only [mem_Icc, neg_div] using abs_le.mp valBound, ?_⟩
  rw [mem_closedBall_zero_iff]
  linarith [slopes near nearMem]

private theorem derivative_bound {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Jet dim → Target} {region : Set (Jet dim)} (compact : IsCompact region)
    (reg : ∀ jet ∈ region, ContDiffAt ℝ ∞ field jet) (degree : ℕ) :
    ∃ cap : ℝ, ∀ jet ∈ region, ‖iteratedFDeriv ℝ degree field jet‖ ≤ cap := by
  apply compact.exists_bound_of_continuousOn
  intro jet inside
  exact ((reg jet inside).iteratedFDeriv_right (m := 0) (by simp)).continuousAt.continuousWithinAt

theorem uniform {slopeBound : ℝ} {flux : Jet dim → Space dim} {drift load : Jet dim → ℝ}
    (fluxReg : ∀ jet ∈ rectangle dim slopeBound, ContDiffAt ℝ ∞ flux jet)
    (driftReg : ∀ jet ∈ rectangle dim slopeBound, ContDiffAt ℝ ∞ drift jet)
    (loadReg : ∀ jet ∈ rectangle dim slopeBound, ContDiffAt ℝ ∞ load jet)
    (symm : ∀ jet ∈ rectangle dim slopeBound, ∀ left right,
      inner ℝ (slopeDerivative flux jet left) right = inner ℝ left (slopeDerivative flux jet right))
    (pos : ∀ jet ∈ rectangle dim slopeBound, ∀ vec ≠ 0, 0 < inner ℝ (slopeDerivative flux jet vec) vec) :
    ∃ lower upper : ℝ, ∃ bounds : ℕ → ℝ, 0 < lower ∧ lower ≤ upper ∧
      ∀ (height : Space dim → ℝ) (scale : ℝ), |scale| ≤ 1 → ContDiffOn ℝ 3 height (ball 0 3) →
        (∀ base ∈ ball 0 3, |height base| ≤ 1) →
        (∀ base ∈ ball 0 3, ‖gradient height base‖ ≤ slopeBound) →
        (∀ base ∈ ball 0 3, divergence flux height base = (drift + scale • load) (firstJet height base)) →
        ControlledEquation (ball 0 3) (max 1 slopeBound) (1 / 4) lower upper bounds flux
          (drift + scale • load) height := by
  let region := rectangle dim slopeBound
  have compact : IsCompact region := (isCompact_closedBall ..).prod (isCompact_Icc.prod (isCompact_closedBall ..))
  have coefReg : ContinuousOn (slopeDerivative flux) region := by
    intro jet inside
    let family (arg : Jet dim) (slope : Space dim) := flux (arg.1, arg.2.1, slope)
    have joint : ContDiffAt ℝ ∞ (Function.uncurry family) (jet, jet.2.2) :=
      (fluxReg jet inside).comp _ (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
    exact (joint.fderiv (f := family) (m := ∞) contDiffAt_snd.snd (by simp)).continuousAt.continuousWithinAt
  obtain ⟨lower, upper, lowerPos, ordered, elliptic⟩ := CompactSchauderFieldBounds.finiteCompactEllipticity
    compact (fun _ : Unit => slopeDerivative flux) (fun _ => coefReg) (fun _ => pos)
  choose fluxCap fluxEst using derivative_bound compact fluxReg
  choose driftCap driftEst using derivative_bound compact driftReg
  choose loadCap loadEst using derivative_bound compact loadReg
  refine ⟨lower, upper, fun degree => max (fluxCap degree) (driftCap degree + loadCap degree),
    lowerPos, ordered, ?_⟩
  intro height scale scaleBound regular values slopes equation
  have sub := tube_subset values slopes
  refine ⟨regular, fun base mem => (values base mem).trans (le_max_left ..),
    fun base mem => (slopes base mem).trans (le_max_right ..), equation, ?_, ?_,
    fun jet inside => symm jet (sub inside), fun jet inside => elliptic () jet (sub inside)⟩
  · intro jet inside
    exact ⟨fluxReg jet (sub inside), (driftReg jet (sub inside)).add (contDiffAt_const.smul (loadReg jet (sub inside)))⟩
  · intro degree jet inside
    have mem := sub inside
    have loadSmooth := (loadReg jet mem).of_le (m := degree) (by simp)
    have driftSmooth := (driftReg jet mem).of_le (m := degree) (by simp)
    refine ⟨(fluxEst degree jet mem).trans (le_max_left ..), le_trans ?_ (le_max_right ..)⟩
    have scaled : ContDiffAt ℝ degree (scale • load) jet := contDiffAt_const.smul loadSmooth
    rw [iteratedFDeriv_add_apply driftSmooth scaled,
      iteratedFDeriv_const_smul_apply loadSmooth]
    apply (norm_add_le ..).trans
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add (driftEst degree jet mem) ((mul_le_of_le_one_left (norm_nonneg _) scaleBound).trans (loadEst degree jet mem))

end Cartan.BufferedGraphJetBounds

import Cartan.Lib.SignedEulerContact
import Cartan.Lib.ContactDensitySlopeConvexity
import Cartan.Lib.FoldedContactFrameCalculus

noncomputable section

open Filter Function Topology

namespace Cartan.FoldedSupportEulerOperator

open SignedEulerContact FoldedContactFrameCalculus

abbrev ChamberState := State (ℝ × ℝ) (Fin 2)

def lag (points : Field (Vec 3)) (param : ℝ) (state : ChamberState) : ℝ :=
  contactDensity points param state.1.1 state.1.2 state.2.1 (state.2.2 0) (state.2.2 1)

def mass (points : Field (Vec 3)) (param : ℝ) (site : ℝ × ℝ) : ℝ :=
  timeWeight param site.1 / timeRate param site.1 * Real.cos (3 * site.2) * (measureSlice points param site.1 site.2).jac

private theorem lag_partials {points : Field (Vec 3)} {param : ℝ} {state : ChamberState}
    (smooth : DifferentiableAt ℝ (lag points param) state) :
    let density := contactDensity points param state.1.1 state.1.2
    let height := state.2.1
    let radial := state.2.2 0
    let angular := state.2.2 1
    deriv (fun vel => density height vel angular) radial = fderiv ℝ (lag points param) state (vertical 0) ∧
      deriv (density height radial) angular = fderiv ℝ (lag points param) state (vertical 1) ∧
      deriv (fun arg => density arg radial angular) height = fderiv ℝ (lag points param) state (0,1,0) := by
  let radialLine := fun vel : ℝ => (state.1,state.2.1,![vel,state.2.2 1])
  let angularLine := fun vel : ℝ => (state.1,state.2.1,![state.2.2 0,vel])
  let heightLine := fun vel : ℝ => (state.1,vel,state.2.2)
  have eta : ![state.2.2 0,state.2.2 1] = state.2.2 := by funext index; fin_cases index <;> rfl
  have baseR : radialLine (state.2.2 0) = state := congrArg (fun slope => (state.1,state.2.1,slope)) eta
  have baseA : angularLine (state.2.2 1) = state := baseR
  have radial : HasDerivAt radialLine (vertical (0 : Fin 2)) (state.2.2 0) := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_pi.mpr ?_))
    intro index
    fin_cases index
    · exact hasDerivAt_id' _
    · exact hasDerivAt_const _ _
  have angular : HasDerivAt angularLine (vertical (1 : Fin 2)) (state.2.2 1) := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_pi.mpr ?_))
    intro index
    fin_cases index
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' _
  have height : HasDerivAt heightLine (0,1,0) state.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  exact ⟨(smooth.hasFDerivAt.comp_hasDerivAt_of_eq _ radial baseR.symm).deriv,
    (smooth.hasFDerivAt.comp_hasDerivAt_of_eq _ angular baseA.symm).deriv,
    (smooth.hasFDerivAt.comp_hasDerivAt_of_eq _ height rfl).deriv⟩

theorem trace_eq {points : Field (Vec 3)} {param : ℝ} {height : Field ℝ} {site : ℝ × ℝ}
    (smooth : ContDiffAt ℝ 2 (uncurry height) site)
    (lagSmooth : ContDiffAt ℝ 2 (lag points param) (jet axisVector (uncurry height) site)) :
    contactTrace points param height site.1 site.2 = euler axisVector (lag points param) (uncurry height) site /
      mass points param site := by
  let full := uncurry height
  let density := lag points param
  let state := jet axisVector full
  let flux := fun index : Fin 2 => fun arg => fderiv ℝ density (state arg) (vertical index)
  let radial : Field ℝ := fun time label => deriv (fun vel => contactDensity points param time label
    (height time label) vel (derivAxis 1 height time label)) (derivAxis 0 height time label)
  let angular : Field ℝ := fun time label => deriv (contactDensity points param time label
    (height time label) (derivAxis 0 height time label)) (derivAxis 1 height time label)
  have stateDiff := jet_hasFDerivAt axisVector smooth
  have fluxDiff (index : Fin 2) : DifferentiableAt ℝ (flux index) site :=
    (ContinuousLinearMap.apply ℝ ℝ (vertical index : ChamberState)).differentiableAt.comp site
      (((lagSmooth.fderiv_right_succ (n := 1)).differentiableAt one_ne_zero).comp site stateDiff.differentiableAt)
  have regular : ∀ᶠ arg in 𝓝 site, DifferentiableAt ℝ density (state arg) :=
    stateDiff.continuousAt.tendsto.eventually ((lagSmooth.eventually (by decide)).mono (fun _ hs => hs.differentiableAt (by decide)))
  have both : ∀ᶠ arg in 𝓝 site, uncurry radial arg = flux 0 arg ∧ uncurry angular arg = flux 1 arg := by
    filter_upwards [smooth.eventually (by decide), regular] with arg hfield hs
    have dx := partial_eq (hfield.differentiableAt (by decide)) 0
    have dz := partial_eq (hfield.differentiableAt (by decide)) 1
    obtain ⟨hr,ha,_⟩ := lag_partials hs
    simpa only [uncurry, radial, angular, dx, dz, state, flux, density, full, jet] using And.intro hr ha
  have radialGerm : uncurry radial =ᶠ[𝓝 site] flux 0 := both.mono fun _ => And.left
  have angularGerm : uncurry angular =ᶠ[𝓝 site] flux 1 := both.mono fun _ => And.right
  have radialDeriv := partial_eq ((fluxDiff 0).congr_of_eventuallyEq radialGerm) 0
  have angularDeriv := partial_eq ((fluxDiff 1).congr_of_eventuallyEq angularGerm) 1
  have dx := partial_eq (smooth.differentiableAt (by decide)) 0
  have dz := partial_eq (smooth.differentiableAt (by decide)) 1
  have direct := (lag_partials regular.self_of_nhds).2.2
  change (derivAxis 0 radial site.1 site.2 + derivAxis 1 angular site.1 site.2 - _) / _ = _
  rw [radialDeriv, angularDeriv, radialGerm.fderiv_eq, angularGerm.fderiv_eq, dx, dz]
  unfold euler
  rw [Fin.sum_univ_two]
  exact congrArg (fun value => (fderiv ℝ (flux 0) site (axisVector 0) + fderiv ℝ (flux 1) site (axisVector 1) - value) /
    mass points param site) direct

theorem contact_order {points : Field (Vec 3)} {param amp : ℝ} {upper trial : Field ℝ} {site : ℝ × ℝ}
    (nonzero : amp ≠ 0) (touch : upper site.1 site.2 = trial site.1 site.2)
    (maximum : IsLocalMax (fun arg : ℝ × ℝ => amp * (upper arg.1 arg.2 - trial arg.1 arg.2)) site)
    (upperSmooth : ContDiffAt ℝ 2 (uncurry upper) site) (trialSmooth : ContDiffAt ℝ 2 (uncurry trial) site)
    (lagSmooth : ContDiffAt ℝ 2 (lag points param) (jet axisVector (uncurry trial) site))
    (weight : 0 ≤ timeWeight param site.1 / timeRate param site.1 * ∏ index : Fin 3,
      sliceGap (parallelSlice points site.1 site.2 (trial site.1 site.2)) index)
    (massSign : 0 ≤ mass points param site) :
    amp * (contactTrace points param upper site.1 site.2 - contactTrace points param trial site.1 site.2) ≤ 0 := by
  have slopes := EulerSupportQuadratic.signed_first (upper := uncurry upper) (trial := uncurry trial)
    nonzero maximum (upperSmooth.differentiableAt (by decide)) (trialSmooth.differentiableAt (by decide))
  have same : jet axisVector (uncurry upper) site = jet axisVector (uncurry trial) site := by
    simp only [jet, slopes, uncurry, touch]
  have sign := signed_order axisVector nonzero touch maximum upperSmooth trialSmooth lagSmooth (fun slope => by
    apply ContactDensitySlopeConvexity.hess_nonneg_of_midpoint lagSmooth
    apply Eventually.of_forall
    intro step
    let common := jet axisVector (uncurry trial) site
    have mid := ContactDensitySlopeConvexity.midpoint points param site.1 site.2 (trial site.1 site.2)
      (common.2.2 0) (common.2.2 1) (step * slope 0) (step * slope 1) weight
    simpa [common, lag, jet, uncurry, Prod.smul_mk, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg] using mid)
  rw [trace_eq upperSmooth (same ▸ lagSmooth), trace_eq trialSmooth lagSmooth, ← sub_div, ← mul_div_assoc]
  exact div_nonpos_of_nonpos_of_nonneg sign massSign

end Cartan.FoldedSupportEulerOperator

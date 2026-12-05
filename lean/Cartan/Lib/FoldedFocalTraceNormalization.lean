import Cartan.Lib.FocalEulerJetCalculus
import Cartan.Lib.FoldedBindingContactGerms
import Cartan.Lib.FoldedContactEulerGerms
import Cartan.Lib.FoldedBarrierFittedRegularity

noncomputable section

open Filter Function Topology Set
open scoped ContDiff

namespace Cartan.FoldedFocalTraceNormalization

open FocalEulerJetCalculus FoldedBindingContactGerms

private theorem raw_rates {points : Field (Vec 3)} {param : ℝ} {site : Site} {value : ℝ} {slope : Site}
    (off : site.2 < wall) (regular : DifferentiableAt ℝ (dividedDensity points param) (site, value, slope)) :
    let density := contactDensity points param site.1 site.2
    let lag := dividedDensity points param
    let coord : Jet := (site, value, slope)
    deriv (fun vel => density value vel slope.2) slope.1 = (wall - site.2) * partialAt lag (slopeSlot (axis 0)) coord ∧
    deriv (density value slope.1) slope.2 = (wall - site.2) * partialAt lag (slopeSlot (axis 1)) coord ∧
    deriv (fun arg => density arg slope.1 slope.2) value = (wall - site.2) * partialAt lag (0, 1, 0) coord := by
  dsimp only
  have scale (arg rad ang : ℝ) : contactDensity points param site.1 site.2 arg rad ang =
      (wall - site.2) * dividedDensity points param (site, arg, rad, ang) := by
    simp only [dividedDensity, divideWall, ite_eq_right off.ne, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr off.ne')]
  have timeRate : HasDerivAt (fun vel => (site, value, vel, slope.2)) (slopeSlot (axis 0)) slope.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))
  have angleRate : HasDerivAt (fun vel => (site, value, slope.1, vel)) (slopeSlot (axis 1)) slope.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
  have heightRate : HasDerivAt (fun arg => (site, arg, slope)) ((0, 1, 0) : Jet) value :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun vel => contactDensity points param site.1 site.2 value vel slope.2) = _ from funext (fun vel => scale value vel slope.2)]
    exact ((regular.hasFDerivAt.comp_hasDerivAt _ timeRate).const_mul _).deriv
  · rw [show contactDensity points param site.1 site.2 value slope.1 = _ from funext (scale value slope.1)]
    exact ((regular.hasFDerivAt.comp_hasDerivAt _ angleRate).const_mul _).deriv
  · rw [show (fun arg => contactDensity points param site.1 site.2 arg slope.1 slope.2) = _ from funext (fun arg => scale arg slope.1 slope.2)]
    exact ((regular.hasFDerivAt.comp_hasDerivAt _ heightRate).const_mul _).deriv

theorem trace_formula {points : Field (Vec 3)} {param : ℝ} {raw : Field ℝ} {height : Site → ℝ} {site : Site}
    (inside : site.2 ∈ Ioo 0 wall) (agree : uncurry raw =ᶠ[𝓝 site] height)
    (smooth : ContDiffAt ℝ 2 height site) (regular : ContDiffAt ℝ 2 (dividedDensity points param) (firstJet height site)) :
    let lag := dividedDensity points param
    contactTrace points param raw site.1 site.2 =
      (regularPart lag height site + flux lag height 1 site / (site.2 - wall)) / dividedMass points param site := by
  let lag := dividedDensity points param
  let momentum := fun index => uncurry (FoldedContactEulerGerms.momentum index points param raw)
  let term := uncurry (FoldedContactEulerGerms.direct points param raw)
  have same (index : Fin 2) : uncurry (derivAxis index raw) =ᶠ[𝓝 site] partialAt height (axis index) := by
    have germ := FoldedHessianMeridianJet.axis_germ (right := curry height) agree index
    exact germ.trans (PhysicalChamberJets.axis_germ (field := curry height) smooth (by decide) index)
  have near : ∀ᶠ loc in 𝓝 site, momentum 0 loc = (wall - loc.2) * flux lag height 0 loc ∧
      momentum 1 loc = (wall - loc.2) * flux lag height 1 loc ∧ term loc = (wall - loc.2) * direct lag height loc := by
    filter_upwards [agree, same 0, same 1, (jet_smooth smooth).continuousAt.tendsto.eventually (regular.eventually (by decide)),
      (continuousAt_snd.eventually_lt continuousAt_const inside.2)] with loc eqn radial angular reg below
    have rates := raw_rates (points := points) (param := param) below (reg.differentiableAt (by decide))
    change raw loc.1 loc.2 = height loc at eqn
    change derivAxis 0 raw loc.1 loc.2 = _ at radial
    change derivAxis 1 raw loc.1 loc.2 = _ at angular
    change (deriv (fun vel => contactDensity points param loc.1 loc.2 (raw loc.1 loc.2) vel _) _ = _) ∧
      (deriv (contactDensity points param loc.1 loc.2 (raw loc.1 loc.2) _) _ = _) ∧
      (deriv (fun arg => contactDensity points param loc.1 loc.2 arg _ _) _ = _)
    rw [eqn, radial, angular]
    exact rates
  have timeLine : HasDerivAt (fun time => (time, site.2)) (axis 0) site.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have labelLine : HasDerivAt (fun label => (site.1, label)) (axis 1) site.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have timeFlux := ((flux_smooth smooth regular 0).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ timeLine
  have labelFlux := ((flux_smooth smooth regular 1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ labelLine
  have timeEq : deriv (fun time => momentum 0 (time, site.2)) site.1 =
      (wall - site.2) * partialAt (flux lag height 0) (axis 0) site :=
    ((timeFlux.const_mul (wall - site.2)).congr_of_eventuallyEq (timeLine.continuousAt.tendsto.eventually (near.mono fun _ h => h.1))).deriv
  have labelEq : deriv (fun label => momentum 1 (site.1, label)) site.2 =
      (0 - 1) * flux lag height 1 site + (wall - site.2) * partialAt (flux lag height 1) (axis 1) site :=
    ((((hasDerivAt_const site.2 wall).sub (hasDerivAt_id _)).mul labelFlux).congr_of_eventuallyEq
      (labelLine.continuousAt.tendsto.eventually (near.mono fun _ h => h.2.1))).deriv
  have directEq := near.self_of_nhds.2.2
  have massEq : FoldedContactEulerGerms.mass points param site.1 site.2 = (wall - site.2) * dividedMass points param site := by
    simp only [FoldedContactEulerGerms.mass, dividedMass, divideWall, ite_eq_right inside.2.ne,
      ← mul_div_assoc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr inside.2.ne')]
  rw [FoldedContactEulerGerms.trace_eq raw (FoldedBarrierFittedRegularity.label_cos inside).ne', massEq]
  change (deriv (fun time => momentum 0 (time, site.2)) site.1 + deriv (fun label => momentum 1 (site.1, label)) site.2 - term site) / _ = _
  rw [timeEq, labelEq, directEq]
  change _ = (regularPart lag height site + flux lag height 1 site / (site.2 - wall)) / _
  unfold regularPart
  rw [← neg_sub wall site.2]
  have algebra (rad ang drift fl dist mass : ℝ) (nz : dist ≠ 0) :
      (dist * rad + ((0 - 1) * fl + dist * ang) - dist * drift) / (dist * mass) =
        (rad + ang - drift + fl / -dist) / mass := by
    by_cases hm : mass = 0
    · simp [hm]
    · field_simp <;> ring
  exact algebra _ _ _ _ _ _ (sub_ne_zero.mpr inside.2.ne')

end Cartan.FoldedFocalTraceNormalization

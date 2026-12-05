import Cartan.Lib.PlaneParametricEulerEquation

noncomputable section

open Function Filter
open scoped ContDiff Topology

namespace Cartan.MeridianHeightJetEuler

open PlaneParametricEulerEquation

abbrev Tube := Plane × ℝ
abbrev TubeMap := Tube → Point
abbrev Lagrangian := Plane → ℝ → ℝ → ℝ → ℝ

def graphSite (height : Field ℝ) (site : Plane) : Tube := (site, uncurry height site)

def graph (tube : TubeMap) (height : Field ℝ) := tube ∘ graphSite height

def vertical (tube : TubeMap) (height : Field ℝ) (site : Plane) : Point :=
  fderiv ℝ tube (graphSite height site) (0, 1)

def liftJet (tube : TubeMap) (site : Plane) (angle radial angular : ℝ) : Jet :=
  (tube (site, angle), fderiv ℝ tube (site, angle) (axis 0, radial),
    fderiv ℝ tube (site, angle) (axis 1, angular))

def graphLag (density : Jet → ℝ) (tube : TubeMap) : Lagrangian := fun site angle radial angular =>
  density (liftJet tube site angle radial angular)

def fluxX (lag : Lagrangian) (height : Field ℝ) (site : Plane) :=
  deriv (fun vel => lag site (uncurry height site) vel (derivAxis 1 height site.1 site.2))
    (derivAxis 0 height site.1 site.2)

def fluxZ (lag : Lagrangian) (height : Field ℝ) (site : Plane) :=
  deriv (lag site (uncurry height site) (derivAxis 0 height site.1 site.2))
    (derivAxis 1 height site.1 site.2)

def direct (lag : Lagrangian) (height : Field ℝ) (site : Plane) :=
  deriv (fun angle => lag site angle (derivAxis 0 height site.1 site.2) (derivAxis 1 height site.1 site.2))
    (uncurry height site)

def numerator (lag : Lagrangian) (height : Field ℝ) (site : Plane) :=
  derivAxis 0 (curry (fluxX lag height)) site.1 site.2 +
    derivAxis 1 (curry (fluxZ lag height)) site.1 site.2 - direct lag height site

theorem jet_graph {tube : TubeMap} {height : Field ℝ} {site : Plane}
    (outer : DifferentiableAt ℝ tube (graphSite height site)) (smooth : DifferentiableAt ℝ (uncurry height) site) :
    jet (graph tube height) site = liftJet tube site (uncurry height site) (derivAxis 0 height site.1 site.2)
      (derivAxis 1 height site.1 site.2) := by
  have chain := outer.hasFDerivAt.comp site ((hasFDerivAt_id site).prodMk smooth.hasFDerivAt)
  simp only [jet, liftJet, tangent, PhysicalChamberJets.axis_eq_fderiv smooth]
  change (_, (fderiv ℝ (tube ∘ graphSite height) site) _, (fderiv ℝ (tube ∘ graphSite height) site) _) = _
  rw [show fderiv ℝ (tube ∘ graphSite height) site = _ from chain.fderiv]
  rfl

private theorem slope_rates (tube : TubeMap) (site : Plane) (angle radial angular : ℝ) :
    HasDerivAt (fun vel => liftJet tube site angle vel angular)
      (firstIn (fderiv ℝ tube (site, angle) (0, 1))) radial ∧
    HasDerivAt (liftJet tube site angle radial)
      (secondIn (fderiv ℝ tube (site, angle) (0, 1))) angular := by
  let linear := fderiv ℝ tube (site, angle)
  have rate (index : Fin 2) (atSlope : ℝ) : HasDerivAt (fun vel => linear (axis index, vel)) (linear (0, 1)) atSlope :=
    linear.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  exact ⟨(hasDerivAt_const _ _).prodMk ((rate 0 radial).prodMk (hasDerivAt_const _ _)),
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (rate 1 angular))⟩

private theorem vertical_rates {tube : TubeMap} {height : Field ℝ} {site : Plane}
    (outer : ContDiffAt ℝ 2 tube (graphSite height site)) (hs : DifferentiableAt ℝ (uncurry height) site) :
    HasDerivAt (fun angle => liftJet tube site angle (derivAxis 0 height site.1 site.2) (derivAxis 1 height site.1 site.2))
      (jet (vertical tube height) site) (uncurry height site) := by
  let loc := graphSite height site
  let up : Tube := (0, 1)
  let hess := fderiv ℝ (fderiv ℝ tube) loc
  have second := ((outer.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have line : HasDerivAt (fun angle : ℝ => (site, angle)) up (uncurry height site) :=
    (hasDerivAt_const _ site).prodMk (hasDerivAt_id _)
  have baseRate := (outer.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ line
  have speedDer := ((ContinuousLinearMap.apply ℝ Point up).hasFDerivAt.comp loc second).comp site
    ((hasFDerivAt_id site).prodMk hs.hasFDerivAt)
  have horizontal (index : Fin 2) : HasDerivAt (fun angle => fderiv ℝ tube (site, angle)
      (axis index, derivAxis index height site.1 site.2)) (tangent (vertical tube height) index site) (uncurry height site) := by
    rw [PhysicalChamberJets.axis_eq_fderiv hs]
    let step : Tube := (axis index, fderiv ℝ (uncurry height) site (axis index))
    have along := ((ContinuousLinearMap.apply ℝ Point step).hasFDerivAt.comp loc second).comp_hasDerivAt _ line
    have actual : tangent (vertical tube height) index site = hess step up := by
      change fderiv ℝ (((ContinuousLinearMap.apply ℝ Point up) ∘ fderiv ℝ tube) ∘ graphSite height) site _ = _
      rw [show fderiv ℝ (((ContinuousLinearMap.apply ℝ Point up) ∘ fderiv ℝ tube) ∘ graphSite height) site = _ from speedDer.fderiv]
      rfl
    rw [actual, ← (outer.isSymmSndFDerivAt (by simp)).eq up step]
    exact along
  exact baseRate.prodMk ((horizontal 0).prodMk (horizontal 1))

theorem numerator_graph {tube : TubeMap} {height : Field ℝ} {density : Jet → ℝ} {site : Plane}
    (outer : ContDiffAt ℝ 2 tube (graphSite height site)) (hs : ContDiffAt ℝ 2 (uncurry height) site)
    (regular : ContDiffAt ℝ 2 density (jet (graph tube height) site)) :
    numerator (graphLag density tube) height site = -residual density (graph tube height) site (vertical tube height site) := by
  let field := graph tube height
  let speed := vertical tube height
  have gs : ContDiffAt ℝ 2 (graphSite height) site := contDiffAt_id.prodMk hs
  have fs : ContDiffAt ℝ 2 field site := outer.comp site gs
  have vs : DifferentiableAt ℝ speed site :=
    (((outer.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).comp site (gs.of_le (by decide))).differentiableAt one_ne_zero
  have dr := (regular.differentiableAt (by decide)).hasFDerivAt
  have eqJet := jet_graph (outer.differentiableAt (by decide)) (hs.differentiableAt (by decide))
  have directEq : direct (graphLag density tube) height site = fderiv ℝ density (jet field site) (jet speed site) := by
    have rate := vertical_rates outer (hs.differentiableAt (by decide))
    have df := dr
    rw [eqJet] at df
    have result := (df.comp_hasDerivAt (uncurry height site) rate).deriv
    rw [show jet field site = _ from eqJet]
    exact result
  have near := ((jet_regular fs).continuousAt.tendsto.eventually (regular.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)))
  have fluxes : ∀ᶠ loc in 𝓝 site,
      fluxX (graphLag density tube) height loc = coefficient density field firstIn loc (speed loc) ∧
      fluxZ (graphLag density tube) height loc = coefficient density field secondIn loc (speed loc) := by
    filter_upwards [near, gs.continuousAt.tendsto.eventually (outer.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)),
      hs.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)] with loc densityAt tubeAt heightAt
    have jets := jet_graph (tubeAt.differentiableAt (by decide)) (heightAt.differentiableAt (by decide))
    have rates := slope_rates tube loc (uncurry height loc) (derivAxis 0 height loc.1 loc.2) (derivAxis 1 height loc.1 loc.2)
    have df := (densityAt.differentiableAt (by decide)).hasFDerivAt
    rw [show jet field loc = _ from jets] at df
    constructor
    · change _ = fderiv ℝ density (jet field loc) _
      rw [show jet field loc = _ from jets]
      have result := (df.comp_hasDerivAt (derivAxis 0 height loc.1 loc.2) rates.1).deriv
      exact result
    · change _ = fderiv ℝ density (jet field loc) _
      rw [show jet field loc = _ from jets]
      exact (df.comp_hasDerivAt _ rates.2).deriv
  have fluxDer (slot : Point →L[ℝ] Jet) : DifferentiableAt ℝ (fun loc => coefficient density field slot loc (speed loc)) site :=
    ((coefficient_regular fs regular slot).differentiableAt one_ne_zero).clm_apply vs
  have along {scalar : Plane → ℝ} {slot : Point →L[ℝ] Jet} (index : Fin 2)
      (agree : scalar =ᶠ[𝓝 site] fun loc => coefficient density field slot loc (speed loc)) :
      derivAxis index (curry scalar) site.1 site.2 = tangent (fun loc => coefficient density field slot loc (speed loc)) index site := by
    rw [PhysicalChamberJets.axis_eq_fderiv (field := curry scalar) (pair := site) ((fluxDer slot).congr_of_eventuallyEq agree)]
    exact congrArg (fun linear : Plane →L[ℝ] ℝ => linear (axis index)) agree.fderiv_eq
  unfold numerator
  rw [along 0 (fluxes.mono fun _ pair => pair.1), along 1 (fluxes.mono fun _ pair => pair.2), directEq,
    rate_divergence fs regular vs]
  abel

theorem numerator_scale_germ {left right : Lagrangian} {site : Plane} (height : Field ℝ) (scale : ℝ)
    (agree : ∀ᶠ loc in 𝓝 site, ∀ angle radial angular, left loc angle radial angular = scale * right loc angle radial angular) :
    numerator left height site = scale * numerator right height site := by
  have fluxes : ∀ᶠ loc in 𝓝 site, fluxX left height loc = scale * fluxX right height loc ∧
      fluxZ left height loc = scale * fluxZ right height loc := by
    filter_upwards [agree] with loc same
    simp only [fluxX, fluxZ, funext (same _ _), same, deriv_const_mul_field, and_self]
  have along (field other : Plane → ℝ) (index : Fin 2) (same : field =ᶠ[𝓝 site] fun loc => scale * other loc) :
      derivAxis index (curry field) site.1 site.2 = scale * derivAxis index (curry other) site.1 site.2 := by
    fin_cases index
    · have eqn := same.comp_tendsto (continuousAt_id.prodMk (continuousAt_const (y := site.2)) : ContinuousAt (fun time => (time, site.2)) site.1)
      exact eqn.deriv_eq.trans (deriv_const_mul_field scale)
    · have eqn := same.comp_tendsto ((continuousAt_const (y := site.1)).prodMk continuousAt_id : ContinuousAt (fun label => (site.1, label)) site.2)
      exact eqn.deriv_eq.trans (deriv_const_mul_field scale)
  unfold numerator direct
  rw [along _ _ 0 (fluxes.mono fun _ pair => pair.1), along _ _ 1 (fluxes.mono fun _ pair => pair.2)]
  simp_rw [agree.self_of_nhds, deriv_const_mul_field]
  ring

end Cartan.MeridianHeightJetEuler

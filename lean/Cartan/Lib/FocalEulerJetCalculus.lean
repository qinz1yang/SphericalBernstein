import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.CurveSecondDerivatives

noncomputable section

open Filter Function Topology
open scoped ContDiff

namespace Cartan.FocalEulerJetCalculus

abbrev Site := ℝ × ℝ
abbrev Jet := Site × ℝ × Site
abbrev axis := PhysicalChamberJets.axis

def partialAt {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    (field : Space → ℝ) (direction : Space) (site : Space) : ℝ := fderiv ℝ field site direction

def firstJet (height : Site → ℝ) (site : Site) : Jet :=
  (site, height site, partialAt height (axis 0) site, partialAt height (axis 1) site)

def slopeSlot (velocity : Site) : Jet := (0, 0, velocity)

def flux (lag : Jet → ℝ) (height : Site → ℝ) (index : Fin 2) :=
  partialAt lag (slopeSlot (axis index)) ∘ firstJet height

def direct (lag : Jet → ℝ) (height : Site → ℝ) :=
  partialAt lag ((0, 1, 0) : Jet) ∘ firstJet height

def regularPart (lag : Jet → ℝ) (height : Site → ℝ) (site : Site) : ℝ :=
  partialAt (flux lag height 0) (axis 0) site + partialAt (flux lag height 1) (axis 1) site - direct lag height site

variable {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]

theorem partial_smooth {field : Space → ℝ} {site : Space} {order : ℕ∞ω}
    (smooth : ContDiffAt ℝ (order + 1) field site) (direction : Space) :
    ContDiffAt ℝ order (partialAt field direction) site :=
  (smooth.fderiv_right le_rfl).clm_apply contDiffAt_const

theorem partial_second {field : Space → ℝ} {site : Space} (smooth : ContDiffAt ℝ 2 field site)
    (outer inner : Space) : partialAt (partialAt field inner) outer site = fderiv ℝ (fderiv ℝ field) site outer inner := by
  have rate := (ContinuousLinearMap.apply ℝ ℝ inner).hasFDerivAt.comp site
    ((smooth.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  exact congrArg (fun linear : Space →L[ℝ] ℝ => linear outer) rate.fderiv

theorem line_second {field : Space → ℝ} {site : Space} (smooth : ContDiffAt ℝ 2 field site) (dir : Space) :
    deriv (deriv (fun step : ℝ => field (site + step • dir))) 0 = partialAt (partialAt field dir) dir site := by
  obtain ⟨along, next⟩ := Calculus.line_second' field site dir smooth
  rw [partial_second smooth]
  exact (next.congr_of_eventuallyEq (along.mono fun _ h => h.deriv)).deriv

theorem jet_smooth {height : Site → ℝ} {site : Site} (smooth : ContDiffAt ℝ 2 height site) :
    ContDiffAt ℝ 1 (firstJet height) site :=
  contDiffAt_id.prodMk ((smooth.of_le (by decide)).prodMk
    ((partial_smooth (order := 1) smooth _).prodMk (partial_smooth (order := 1) smooth _)))

theorem flux_smooth {lag : Jet → ℝ} {height : Site → ℝ} {site : Site} (smooth : ContDiffAt ℝ 2 height site)
    (regular : ContDiffAt ℝ 2 lag (firstJet height site)) (index : Fin 2) :
    ContDiffAt ℝ 1 (flux lag height index) site :=
  (partial_smooth (order := 1) regular _).comp site (jet_smooth smooth)

theorem regularPart_continuous {lag : Jet → ℝ} {height : Site → ℝ} {site : Site} (smooth : ContDiffAt ℝ 2 height site)
    (regular : ContDiffAt ℝ 2 lag (firstJet height site)) : ContinuousAt (regularPart lag height) site :=
  ((partial_smooth (order := 0) (flux_smooth smooth regular 0) _).continuousAt.add
    (partial_smooth (order := 0) (flux_smooth smooth regular 1) _).continuousAt).sub
    (((partial_smooth (order := 1) regular _).comp site (jet_smooth smooth)).continuousAt)

theorem flux_rate {lag : Jet → ℝ} {height : Site → ℝ} {site : Site} (smooth : ContDiffAt ℝ 2 height site)
    (regular : ContDiffAt ℝ 2 lag (firstJet height site)) (index : Fin 2) (dir : Site) :
    partialAt (flux lag height index) dir site =
      fderiv ℝ (partialAt lag (slopeSlot (axis index))) (firstJet height site)
        (dir, partialAt height dir site, partialAt (partialAt height (axis 0)) dir site,
          partialAt (partialAt height (axis 1)) dir site) := by
  have rate := (hasFDerivAt_id site).prodMk ((smooth.differentiableAt (by decide)).hasFDerivAt.prodMk
    (((partial_smooth (order := 1) smooth (axis 0)).differentiableAt one_ne_zero).hasFDerivAt.prodMk
      ((partial_smooth (order := 1) smooth (axis 1)).differentiableAt one_ne_zero).hasFDerivAt))
  have chain := ((partial_smooth (order := 1) regular (slopeSlot (axis index))).differentiableAt one_ne_zero).hasFDerivAt.comp site rate
  exact congrArg (fun linear : Site →L[ℝ] ℝ => linear dir) chain.fderiv

end Cartan.FocalEulerJetCalculus

import Cartan.Lib.FoldedFocalContactJets

noncomputable section

open Filter Topology

namespace Cartan.FoldedFocalEulerContraction

open FocalEulerJetCalculus FoldedFocalContactJets FoldedBindingContactGerms

def diagonalCoefficient (lag : Jet → ℝ) (coord : Jet) (index : Fin 2) : ℝ :=
  partialAt (partialAt lag (slopeSlot (axis index))) (slopeSlot (axis index)) coord

theorem diagonalCoefficient_nonneg {points : Field (Vec 3)} {param : ℝ} {site : Site} {value : ℝ} {slope : Site}
    (regular : ContDiffAt ℝ 2 (dividedDensity points param) (site, value, slope))
    (positive : NonnegativeSlopeHessianAt points param site.1 site.2 value) (index : Fin 2) :
    0 ≤ diagonalCoefficient (dividedDensity points param) (site, value, slope) index := by
  rw [diagonalCoefficient, ← line_second regular]
  have along (step : ℝ) : ((site, value, slope) : Jet) + step • slopeSlot (axis index) =
      (site, value, slope + step • axis index) := by simp [slopeSlot, Prod.smul_mk, Prod.mk_add_mk]
  simp only [along]
  exact positive slope (axis index)

theorem flux_gap_nonpos {lag : Jet → ℝ} {first second : Site → ℝ} {site : Site} {sign : ℝ}
    (contact : Comparison first second sign site) (hf : ContDiffAt ℝ 2 first site) (hs : ContDiffAt ℝ 2 second site)
    (regular : ContDiffAt ℝ 2 lag (firstJet first site)) (index : Fin 2)
    (positive : 0 ≤ diagonalCoefficient lag (firstJet first site) index) :
    sign * (partialAt (flux lag first index) (axis index) site - partialAt (flux lag second index) (axis index) site) ≤ 0 := by
  let accel := fun (field : Site → ℝ) (inner outer : Fin 2) => partialAt (partialAt field (axis inner)) (axis outer) site
  let velocity := fun (field : Site → ℝ) (outer : Fin 2) => ((axis outer, partialAt field (axis outer) site,
    accel field 0 outer, accel field 1 outer) : Jet)
  have same (dir : Site) : partialAt first dir site = partialAt second dir site := congrArg (fun linear : Site →L[ℝ] ℝ => linear dir) contact.slope
  have jump : velocity first index - velocity second index =
      (accel first index index - accel second index index) • slopeSlot (axis index) := by
    fin_cases index
    · have mix : accel first 1 0 = accel second 1 0 := contact.mixed 1 0 (by decide)
      simp [velocity, same, mix, slopeSlot, axis, PhysicalChamberJets.axis, Prod.smul_mk, Prod.mk_sub_mk]
    · have mix : accel first 0 1 = accel second 0 1 := contact.mixed 0 1 (by decide)
      simp [velocity, same, mix, slopeSlot, axis, PhysicalChamberJets.axis, Prod.smul_mk, Prod.mk_sub_mk]
  have other := contact.jet_eq ▸ regular
  rw [flux_rate hf regular, flux_rate hs other, ← contact.jet_eq]
  let linear := fderiv ℝ (partialAt lag (slopeSlot (axis index))) (firstJet first site)
  change sign * (linear (velocity first index) - linear (velocity second index)) ≤ 0
  rw [← map_sub, jump, map_smul]
  change sign * ((accel first index index - accel second index index) * diagonalCoefficient lag (firstJet first site) index) ≤ 0
  rw [← mul_assoc]
  exact mul_nonpos_of_nonpos_of_nonneg (contact.diagonal index) positive

end Cartan.FoldedFocalEulerContraction

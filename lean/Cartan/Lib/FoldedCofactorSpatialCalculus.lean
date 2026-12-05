import Cartan.Defs

noncomputable section

namespace Cartan.FoldedCofactorSpatialCalculus

theorem quotient_differentiableAt {num den : ℝ × ℝ → ℂ} {site : ℝ × ℝ}
    (hn : DifferentiableAt ℝ num site) (hd : DifferentiableAt ℝ den site) (hne : den site ≠ 0) :
    DifferentiableAt ℝ (fun arg => num arg / den arg) site := by
  simp only [div_eq_mul_inv]
  exact hn.mul (hd.inv hne)

theorem derivAxis_contDiffAt {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Field Target} {order : WithTop ℕ∞} {site : ℝ × ℝ} (axis : Fin 2)
    (hfield : ContDiffAt ℝ (order + 1) (fun arg : ℝ × ℝ => field arg.1 arg.2) site) :
    ContDiffAt ℝ order (fun arg : ℝ × ℝ => derivAxis axis field arg.1 arg.2) site := by
  by_cases hzero : axis = 0
  · simp only [derivAxis, hzero, ite_true]
    have joint : ContDiffAt ℝ (order + 1)
        (Function.uncurry (fun (pair : ℝ × ℝ) value => field value pair.2)) (site, site.1) :=
      hfield.comp (g := fun arg : ℝ × ℝ => field arg.1 arg.2) (site, site.1) (show ContDiffAt ℝ (order + 1)
        (fun arg : (ℝ × ℝ) × ℝ => (arg.2, arg.1.2)) (site, site.1) by fun_prop)
    simpa only [fderiv_apply_one_eq_deriv] using
      (joint.fderiv_succ (g := Prod.fst) contDiffAt_fst).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  · simp only [derivAxis, hzero, ite_false]
    have joint : ContDiffAt ℝ (order + 1)
        (Function.uncurry (fun (pair : ℝ × ℝ) => field pair.1)) (site, site.2) :=
      hfield.comp (g := fun arg : ℝ × ℝ => field arg.1 arg.2) (site, site.2) (show ContDiffAt ℝ (order + 1)
        (fun arg : (ℝ × ℝ) × ℝ => (arg.1.1, arg.2)) (site, site.2) by fun_prop)
    simpa only [fderiv_apply_one_eq_deriv] using
      (joint.fderiv_succ (g := Prod.snd) contDiffAt_snd).clm_apply (contDiffAt_const (c := (1 : ℝ)))

theorem rawColumns_differentiableAt {ray : Field (Fin 4 → ℂ)} {site : ℝ × ℝ}
    (hray : ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => ray arg.1 arg.2) site)
    (hradius : Real.sin site.1 ≠ 0) (row : Fin 3) (slot : Fin 4) :
    DifferentiableAt ℝ (fun arg : ℝ × ℝ => rawColumns ray arg.1 arg.2 row slot) site := by
  have partials (axis : Fin 2) := differentiableAt_pi.mp
    ((derivAxis_contDiffAt (order := 1) axis hray).differentiableAt (by decide)) slot
  fin_cases row
  · exact differentiableAt_pi.mp (hray.differentiableAt (by decide)) slot
  · exact partials 0
  · have hsin : DifferentiableAt ℝ (fun arg : ℝ × ℝ => (Real.sin arg.1 : ℂ)) site :=
      Complex.ofRealCLM.differentiableAt.comp site differentiableAt_fst.sin
    exact quotient_differentiableAt (partials 1) hsin (Complex.ofReal_ne_zero.mpr hradius)

theorem exteriorNormal_differentiableAt {cols : ℝ × ℝ → Fin 3 → Fin 4 → ℂ} {site : ℝ × ℝ}
    (hcols : ∀ row slot, DifferentiableAt ℝ (fun arg => cols arg row slot) site) (slot : Fin 4) :
    DifferentiableAt ℝ (fun arg => exteriorNormal (cols arg) slot) site := by
  simp only [exteriorNormal, Matrix.det_fin_three, Matrix.of_apply]
  fun_prop (disch := assumption)

theorem gap_differentiableAt {point : ℝ × ℝ → Fin 4 → ℂ} {site : ℝ × ℝ}
    (hpoint : ∀ slot, DifferentiableAt ℝ (fun arg => point arg slot) site) (index : Fin 3) :
    DifferentiableAt ℝ (fun arg => gap (point arg) index) site := by
  fin_cases index
  · exact hpoint 0
  · exact (hpoint 0).add ((hpoint 1).const_mul _)
  · exact (hpoint 0).sub ((hpoint 1).const_mul _)

end Cartan.FoldedCofactorSpatialCalculus

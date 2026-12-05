import Cartan.Lib.FoldedForceRayAlgebra
import Cartan.Lib.FoldedCofactorSpatialCalculus
import Cartan.Lib.PhysicalChamberJets

noncomputable section

namespace Cartan.FoldedForceJetCalculus

open Function Filter Topology FoldedForceRayAlgebra PhysicalChamberJets
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem axis_congr {left right : Field E} {site : ℝ × ℝ}
    (equal : uncurry left =ᶠ[𝓝 site] uncurry right) (idx : Fin 2) :
    derivAxis idx left site.1 site.2 = derivAxis idx right site.1 site.2 := by
  by_cases zero : idx = 0
  · simpa [derivAxis, zero, comp_def, uncurry] using
      (equal.comp_tendsto (continuous_id.prodMk (continuous_const (y := site.2))).continuousAt).deriv_eq
  · simpa [derivAxis, zero, comp_def, uncurry] using
      (equal.comp_tendsto (continuous_const.prodMk continuous_id : Continuous (fun arg : ℝ => (site.1,arg))).continuousAt).deriv_eq

theorem axis_map (linear : E →L[ℝ] F) {field : Field E} {site : ℝ × ℝ}
    (diff : DifferentiableAt ℝ (uncurry field) site) (idx : Fin 2) :
    derivAxis idx (fun first second => linear (field first second)) site.1 site.2 =
      linear (derivAxis idx field site.1 site.2) := by
  have chain := linear.hasFDerivAt.comp site diff.hasFDerivAt
  rw [axis_eq_fderiv (field := fun first second => linear (field first second)) chain.differentiableAt,
    axis_eq_fderiv diff]
  change (fderiv ℝ (linear ∘ uncurry field) site) _ = _
  rw [chain.fderiv]
  rfl

theorem axes_map (linear : E →L[ℝ] F) {field : Field E} {site : ℝ × ℝ}
    (reg : ContDiffAt ℝ 2 (uncurry field) site) (first second : Fin 2) :
    derivAxis first (derivAxis second (fun beta label => linear (field beta label))) site.1 site.2 =
      linear (derivAxis first (derivAxis second field) site.1 site.2) := by
  have germ : uncurry (derivAxis second (fun beta label => linear (field beta label))) =ᶠ[𝓝 site]
      uncurry (fun beta label => linear (derivAxis second field beta label)) := by
    filter_upwards [reg.eventually (by decide)] with pos hpos using axis_map linear (hpos.differentiableAt (by decide)) second
  rw [axis_congr germ]
  exact axis_map linear (field := derivAxis second field) (site := site)
    ((FoldedCofactorSpatialCalculus.derivAxis_contDiffAt (order := 1) second reg).differentiableAt (by decide)) first

theorem axis_smul {weight : Field ℝ} {field : Field E} {site : ℝ × ℝ}
    (dw : DifferentiableAt ℝ (uncurry weight) site) (df : DifferentiableAt ℝ (uncurry field) site) (idx : Fin 2) :
    derivAxis idx (fun beta label => weight beta label • field beta label) site.1 site.2 =
      weight site.1 site.2 • derivAxis idx field site.1 site.2 + derivAxis idx weight site.1 site.2 • field site.1 site.2 := by
  have rule := dw.hasFDerivAt.smul df.hasFDerivAt
  rw [axis_eq_fderiv (field := fun beta label => weight beta label • field beta label) rule.differentiableAt,
    axis_eq_fderiv dw, axis_eq_fderiv df]
  change (fderiv ℝ (uncurry weight • uncurry field) site) _ = _
  rw [rule.fderiv]
  rfl

theorem axes_smul {weight : Field ℝ} {field : Field E} {site : ℝ × ℝ}
    (hw : ContDiffAt ℝ 2 (uncurry weight) site) (hf : ContDiffAt ℝ 2 (uncurry field) site) (first second : Fin 2) :
    derivAxis first (derivAxis second (fun beta label => weight beta label • field beta label)) site.1 site.2 =
      weight site.1 site.2 • derivAxis first (derivAxis second field) site.1 site.2 +
      derivAxis first weight site.1 site.2 • derivAxis second field site.1 site.2 +
      derivAxis second weight site.1 site.2 • derivAxis first field site.1 site.2 +
      derivAxis first (derivAxis second weight) site.1 site.2 • field site.1 site.2 := by
  let left := fun beta label => weight beta label • derivAxis second field beta label
  let right := fun beta label => derivAxis second weight beta label • field beta label
  have germ : uncurry (derivAxis second (fun beta label => weight beta label • field beta label)) =ᶠ[𝓝 site]
      uncurry (fun beta label => left beta label + right beta label) := by
    filter_upwards [hw.eventually (by decide), hf.eventually (by decide)] with pos hp hq using
      axis_smul (hp.differentiableAt (by decide)) (hq.differentiableAt (by decide)) second
  have dwt := (FoldedCofactorSpatialCalculus.derivAxis_contDiffAt (order := 1) second hw).differentiableAt (by decide)
  have dft := (FoldedCofactorSpatialCalculus.derivAxis_contDiffAt (order := 1) second hf).differentiableAt (by decide)
  have dw := hw.differentiableAt (by decide)
  have df := hf.differentiableAt (by decide)
  have dl : DifferentiableAt ℝ (uncurry left) site := dw.smul dft
  have dr : DifferentiableAt ℝ (uncurry right) site := dwt.smul df
  have add := dl.hasFDerivAt.add dr.hasFDerivAt
  rw [axis_congr germ, axis_eq_fderiv (field := fun beta label => left beta label + right beta label) add.differentiableAt]
  change (fderiv ℝ (uncurry left + uncurry right) site) _ = _
  rw [add.fderiv, ContinuousLinearMap.add_apply, ← axis_eq_fderiv dl, ← axis_eq_fderiv dr,
    show derivAxis first left site.1 site.2 = _ from axis_smul (field := derivAxis second field) dw dft first,
    show derivAxis first right site.1 site.2 = _ from axis_smul (weight := derivAxis second weight) dwt df first, add_assoc]
  abel

def stretchLinear (scale : ℝ) : Vec 4 →L[ℝ] Vec 4 := LinearMap.toContinuousLinearMap
  { toFun := axialStretch scale
    map_add' := by intro left right; ext idx; fin_cases idx <;> simp [axialStretch, FoldedMeridianUndilation.stretch, mul_add]
    map_smul' := by intro weight point; exact FoldedMeridianUndilation.stretch_smul scale weight point }

theorem inverse_fields {scale : ℝ} (hs : 0 < scale) (field : Field (Vec 4)) :
    field = fun beta label => stretchLinear scale (‖axialStretch scale⁻¹ (field beta label)‖ •
      direction (axialStretch scale⁻¹ (field beta label))) := by
  funext beta label
  have cancel (vec : Vec 4) : ‖vec‖ • direction vec = vec := by
    by_cases h : vec = 0
    · simp [h, direction]
    · simp [direction, smul_smul, norm_ne_zero_iff.mpr h]
  rw [cancel]
  ext idx
  fin_cases idx <;> simp [stretchLinear, axialStretch, FoldedMeridianUndilation.stretch, hs.ne']

theorem sphere_perps {field : Field (Vec 4)} {site : ℝ × ℝ} (reg : DifferentiableAt ℝ (uncurry field) site)
    (unit : ∀ᶠ pos : ℝ × ℝ in 𝓝 site, ‖field pos.1 pos.2‖ = 1) (idx : Fin 2) :
    ⟪field site.1 site.2, derivAxis idx field site.1 site.2⟫_ℝ = 0 := by
  have germ : uncurry (fun beta label => ⟪field beta label,field beta label⟫_ℝ) =ᶠ[𝓝 site]
      uncurry (fun _ _ => (1 : ℝ)) := by
    filter_upwards [unit] with pos hp using (real_inner_self_eq_norm_sq _).trans (by simp [hp, uncurry])
  have h := axis_congr germ idx
  have deriv := reg.hasFDerivAt.inner ℝ reg.hasFDerivAt
  rw [axis_eq_fderiv (field := fun beta label => ⟪field beta label,field beta label⟫_ℝ) deriv.differentiableAt] at h
  change (fderiv ℝ (fun pos => ⟪uncurry field pos,uncurry field pos⟫_ℝ) site) _ = _ at h
  rw [deriv.fderiv] at h
  simp only [derivAxis, deriv_const, ite_self] at h
  rw [axis_eq_fderiv reg]
  change ⟪field site.1 site.2, fderiv ℝ (uncurry field) site (axis idx)⟫_ℝ +
    ⟪fderiv ℝ (uncurry field) site (axis idx), field site.1 site.2⟫_ℝ = 0 at h
  rw [real_inner_comm (fderiv ℝ (uncurry field) site (axis idx))] at h
  rw [real_inner_comm]
  linarith

end Cartan.FoldedForceJetCalculus

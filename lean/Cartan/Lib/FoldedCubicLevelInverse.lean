import Cartan.Lib.FoldedCubicMeridianFrame
import Cartan.Lib.FoldedMatrixMeridianFormula
import Cartan.Lib.FoldedSmoothSquareInverse

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Cartan.FoldedCubicLevelInverse

open Folded FoldedCenterPreparation FoldedCubicMeridianFrame FoldedSquareInverse
open FoldedSmoothSquareInverse FoldedMatrixMeridianFormula
open FoldedMatrixCoefficients hiding Plane

def angleOf (radial : ℝ) := arcsin (√radial)

def inputs (site : Plane) : Plane := (sin (angleOf site.1), site.2)

def axial (data : MovingData) (rows : BandRows) (site : Plane) :=
  (cos (angleOf site.1) * axialCoeff data rows (inputs site)) ^ 2

def inverse (data : MovingData) (rows : BandRows) (site : Plane) :=
  sInf {radial ∈ Icc (0 : ℝ) 1 | axial data rows (radial, site.2) = logSquare site.1}

theorem axial_eq (data : MovingData) (rows : BandRows) (label radial : ℝ) :
    axialSquare (roundSection data rows) label radial = axial data rows (radial, phase label) := by
  rw [axialSquare, roundSection_formula]
  rfl

theorem inverse_eq (data : MovingData) (rows : BandRows) (time label : ℝ) :
    inverse data rows (time, phase label) = sourceAt (roundSection data rows) (logSquare time, label) := by
  simp only [inverse, sourceAt, axial_eq]

theorem beta_eq (data : MovingData) (rows : BandRows) (time label : ℝ) :
    sectionBeta (roundSection data rows) time label = angleOf (inverse data rows (time, phase label)) := by
  rw [inverse_eq]; rfl

theorem inverse_facts {data : MovingData} {rows : BandRows} (buffer : SectionBuffer (roundSection data rows))
    {site : Plane} (member : site ∈ strip) :
    inverse data rows site ∈ Ioo (0 : ℝ) 1 ∧ axial data rows (inverse data rows site, site.2) = logSquare site.1 := by
  obtain ⟨time, value⟩ := site
  obtain ⟨label, valid, rfl⟩ := exists_phase member.2
  rw [inverse_eq, ← axial_eq]
  exact sourceAt_facts buffer (logSquare_mem time) valid

private theorem angle_smooth {radial : ℝ} (inside : radial ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ angleOf radial := by
  have small : √radial < 1 := (sqrt_lt' (by norm_num)).mpr (by simpa using inside.2)
  exact (Real.contDiffAt_arcsin (by linarith [sqrt_nonneg radial]) small.ne).comp radial
    (contDiffAt_id.sqrt inside.1.ne')

private theorem coeff_regular {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) {site : Plane}
    (inside : site.1 ∈ Ioo (0 : ℝ) 1) (valid : site.2 ∈ Icc (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun pos => radialCoeff data rows (inputs pos)) site ∧
    ContDiffAt ℝ ∞ (fun pos => transverseCoeff data rows (inputs pos)) site ∧
    ContDiffAt ℝ ∞ (fun pos => axialCoeff data rows (inputs pos)) site ∧
    ContDiffAt ℝ ∞ (fun pos => heightCoeff data rows (inputs pos)) site := by
  have smoothAngle := (angle_smooth inside).comp site contDiffAt_fst
  have sm : ContDiffAt ℝ ∞ inputs site := smoothAngle.sin.prodMk contDiffAt_snd
  have small : √site.1 < 1 := (sqrt_lt' (by norm_num)).mpr (by simpa using inside.2)
  have sine : sin (angleOf site.1) = √site.1 := sin_arcsin (by linarith [sqrt_nonneg site.1]) small.le
  have radialIn : radial (inputs site) ∈ Ioc 0 1 := by
    change sin (angleOf site.1) ^ 2 ∈ Ioc 0 1
    rw [sine, sq_sqrt inside.1.le]
    exact ⟨inside.1, inside.2.le⟩
  have angularIn : angular (inputs site) ≤ 1 := by
    change site.2 ^ 2 ≤ 1
    nlinarith [valid.1, valid.2, mul_nonneg (sub_nonneg.mpr valid.2) (show 0 ≤ 1 + site.2 by linarith [valid.1])]
  obtain ⟨label, hl, he⟩ := exists_phase valid
  have hs : 0 < normalSq data.base (inputs site) := by
    have eq : inputs site = parameters (angleOf site.1) label := Prod.ext rfl he.symm
    rw [eq]; exact normalSq_positive data tube hl
  obtain ⟨hr, ht, ha, hh⟩ := coefficients_smooth data rows regular _ radialIn angularIn hs
  exact ⟨hr.comp site sm, ht.comp site sm, ha.comp site sm, hh.comp site sm⟩

private theorem axial_regular {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (site : Plane)
    (inside : site.1 ∈ Ioo (0 : ℝ) 1) (valid : site.2 ∈ Icc (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (axial data rows) site := by
  have hb : ContDiffAt ℝ ∞ (fun pos : Plane => angleOf pos.1) site :=
    (angle_smooth inside).comp site contDiffAt_fst
  exact (hb.cos.mul (coeff_regular tube regular inside valid).2.2.1).pow 2

private theorem implicit_on_strip (model : Plane → ℝ) (target : ℝ → ℝ) (root : Plane → ℝ)
    (level : ContDiff ℝ ∞ target) (site : Plane) (member : site ∈ strip) (radial : ℝ)
    (inside : radial ∈ Ioo (0 : ℝ) 1) (value : model (radial, site.2) = target site.1)
    (sa : ContDiffAt ℝ ∞ model (radial, site.2)) (negative : deriv (fun arg => model (arg, site.2)) radial < 0)
    (recover : ∀ pos ∈ strip, ∀ next ∈ Ioo (0 : ℝ) 1, model (next, pos.2) = target pos.1 → root pos = next) :
    ContDiffWithinAt ℝ ∞ root strip site := by
  let residual := fun pos : Plane × ℝ => model (pos.2, pos.1.2) - target pos.1.1
  have sr : ContDiffAt ℝ ∞ residual (site, radial) :=
    (sa.comp (site, radial) (contDiffAt_snd.prodMk (contDiffAt_snd.comp (site, radial) contDiffAt_fst))).sub
    (level.contDiffAt.comp (site, radial) (contDiffAt_fst.comp (site, radial) contDiffAt_fst))
  let linear := fderiv ℝ residual (site, radial) ∘L ContinuousLinearMap.inr ℝ Plane ℝ
  have partialDeriv : HasFDerivAt (fun arg => residual (site, arg)) linear radial :=
    (sr.differentiableAt (by simp)).hasFDerivAt.comp radial (hasFDerivAt_prodMk_right site radial)
  have neg : deriv (fun arg => residual (site, arg)) radial < 0 := by
    change deriv (fun arg => model (arg, site.2) - target site.1) radial < 0
    rwa [deriv_sub_const]
  have equiv := partialDeriv.differentiableAt.hasDerivAt.hasFDerivAt_equiv neg.ne
  have inv : linear.IsInvertible := ⟨_, equiv.unique partialDeriv⟩
  let branch := sr.implicitFunction (by simp) inv
  have atSite : branch site = radial := sr.implicitFunction_apply_self (by simp) inv
  have smooth : ContDiffAt ℝ ∞ branch site := sr.contDiffAt_implicitFunction (by simp) inv
  have near : ∀ᶠ pos in 𝓝 site, branch pos ∈ Ioo (0 : ℝ) 1 :=
    smooth.continuousAt (isOpen_Ioo.mem_nhds (atSite.symm ▸ inside))
  apply smooth.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ member
  filter_upwards [self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds,
    (sr.eventually_apply_implicitFunction (by simp) inv).filter_mono nhdsWithin_le_nhds] with pos hpos hr eq
  change model (branch pos, pos.2) - target pos.1 = model (radial, site.2) - target site.1 at eq
  exact recover pos hpos _ hr (by linarith only [eq, value])

theorem inverse_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows)) :
    ContDiffOn ℝ ∞ (inverse data rows) strip := by
  intro site member
  let radial := inverse data rows site
  obtain ⟨inside, value⟩ := inverse_facts buffer member
  have level : ContDiff ℝ ∞ logSquare := by
    unfold logSquare FoldedSlice.targetLevel
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).div
      (contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))) (fun _ => by positivity)
  apply implicit_on_strip (axial data rows) logSquare (inverse data rows) level site member radial inside value
  · exact axial_regular tube regular (radial, site.2) inside member.2
  · obtain ⟨label, valid, phaseEq⟩ := exists_phase member.2
    have descent := (buffer.radial label valid).2.2.2 radial (Ioo_subset_Icc_self inside)
    change derivWithin (axialSquare (roundSection data rows) label) (Icc 0 1) radial < 0 at descent
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds inside.1 inside.2)] at descent
    have eq : (fun arg => axial data rows (arg, site.2)) = axialSquare (roundSection data rows) label :=
      funext fun arg => (phaseEq ▸ (axial_eq data rows label arg)).symm
    rwa [eq]
  · rintro ⟨time, val⟩ hm next hr test
    obtain ⟨label, valid, rfl⟩ := exists_phase hm.2
    rw [inverse_eq]
    exact inf_square_eq buffer valid (Ioo_subset_Icc_self (logSquare_mem time)) (Ioo_subset_Icc_self hr)
      ((axial_eq data rows label next).trans test)

def raw (data : MovingData) (rows : BandRows) (site : Plane) : Vec 3 :=
  let pos := inputs (inverse data rows site, site.2)
  !₂[radialCoeff data rows pos, transverseCoeff data rows pos, heightCoeff data rows pos]

theorem raw_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows)) :
    ContDiffOn ℝ ∞ (raw data rows) strip := by
  intro site member
  have route := ((inverse_smooth tube regular buffer).prodMk contDiffOn_snd) site member
  obtain ⟨hr, ht, _, hh⟩ := coeff_regular tube regular (site := (inverse data rows site, site.2))
    (inverse_facts buffer member).1 member.2
  apply (contDiffWithinAt_piLp 2).mpr
  intro index
  fin_cases index
  · exact hr.comp_contDiffWithinAt site route
  · exact ht.comp_contDiffWithinAt site route
  · exact hh.comp_contDiffWithinAt site route

theorem slice_eq (data : MovingData) (rows : BandRows) (time label : ℝ) :
    sectionSlice (roundSection data rows) time label = direction (place label (raw data rows (time, phase label))) := by
  rw [sectionSlice, beta_eq, roundSection_formula]
  rfl

end Cartan.FoldedCubicLevelInverse

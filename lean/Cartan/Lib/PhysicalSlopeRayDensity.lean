import Cartan.Lib.SlopeJetPartialRegularity
import Cartan.Lib.TransverseGramLine
import Cartan.Lib.PositiveQuadraticCurvature

noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace Cartan.PhysicalSlopeRayDensity

open Round PhysicalSlopeCharts DivergenceJets

variable {dim amb : ℕ} {param field : Vec dim → Vec amb}

def ray (param field : Vec dim → Vec amb) (point : Vec dim × ℝ) : Vec amb :=
  normalPoint (param point.1) (field point.1) point.2

theorem ray_regular (hp : ContDiffOn ℝ 4 param (ball 0 4)) (hr : RegularRay param field)
    {point : Vec dim × ℝ} (hb : point.1 ∈ ball (0 : Vec dim) 4) :
    ContDiffAt ℝ 3 (ray param field) point := by
  have hparam := ((hp.contDiffAt (isOpen_ball.mem_nhds hb)).of_le (show (3 : ℕ∞ω) ≤ 4 by norm_num)).comp point contDiffAt_fst
  have hfield := (hr.1.contDiffAt (isOpen_ball.mem_nhds hb)).comp point contDiffAt_fst
  exact (contDiffAt_snd.cos.smul hparam).add (contDiffAt_snd.sin.smul hfield)

theorem density_eq_frame {base : Vec dim} {value : ℝ}
    (hd : DifferentiableAt ℝ (ray param field) (base, value)) (slope : Vec dim) :
    density param field (base, value, slope) = Real.sqrt (Matrix.gram ℝ
      (TransverseGramLine.frame (fderiv ℝ (ray param field) (base, value)) slope)).det := by
  let affine := fun pos : Vec dim => value + ⟪slope, pos - base⟫_ℝ
  have atBase : affine base = value := by simp [affine]
  have ha : HasFDerivAt affine (innerSL ℝ slope) base := by
    have hid : HasFDerivAt (fun pos : Vec dim => pos - base) (ContinuousLinearMap.id ℝ (Vec dim)) base :=
      (hasFDerivAt_id base).sub_const base
    exact (((innerSL ℝ slope).hasFDerivAt.comp base hid).const_add value)
  let lift := (ContinuousLinearMap.id ℝ (Vec dim)).prod (innerSL ℝ slope)
  have hgraph : HasFDerivAt (graphChart param field affine)
      ((fderiv ℝ (ray param field) (base, value)).comp lift) base := by
    have h : HasFDerivAt (ray param field) (fderiv ℝ (ray param field) (base, value)) (base, affine base) := by
      rw [atBase]
      exact hd.hasFDerivAt
    exact h.comp base ((hasFDerivAt_id base).prodMk ha)
  have heq : metric (graphChart param field affine) base = Matrix.gram ℝ
      (TransverseGramLine.frame (fderiv ℝ (ray param field) (base, value)) slope) := by
    have happ (idx : Fin dim) : lift (Round.axis idx) = (Round.axis idx, slope idx) := by
      ext1
      · rfl
      · change ⟪slope, EuclideanSpace.single idx 1⟫_ℝ = _
        simp [EuclideanSpace.inner_single_right]
    ext row col
    simp only [metric, first, hgraph.fderiv, ContinuousLinearMap.comp_apply, happ,
      Matrix.gram_apply, TransverseGramLine.frame]
  exact congrArg (fun mat : Square dim => Real.sqrt mat.det) heq

theorem density_regular (hp : ContDiffOn ℝ 4 param (ball 0 4)) (hr : RegularRay param field)
    {jet : Jet dim} (hb : jet.1 ∈ ball (0 : Vec dim) 4) (ht : |jet.2.1| < 1 / 1024) :
    ContDiffAt ℝ 2 (density param field) jet := by
  let rayMap := ray param field
  let linear := fun pos : Jet dim => fderiv ℝ rayMap (pos.1, pos.2.1)
  let columns := fun pos : Jet dim => TransverseGramLine.frame (linear pos) pos.2.2
  have hlin : ContDiffAt ℝ 2 linear jet :=
    ((ray_regular hp hr (point := (jet.1, jet.2.1)) hb).fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).comp
      (f := fun pos : Jet dim => (pos.1, pos.2.1)) jet (by fun_prop)
  have hcol (idx : Fin dim) : ContDiffAt ℝ 2 (fun pos => columns pos idx) jet := by
    apply hlin.clm_apply
    change ContDiffAt ℝ 2 (fun pos : Jet dim => (Round.axis idx, pos.2.2 idx)) jet
    fun_prop
  have hgram := Angular.contDiffAt_coordinateDet (field := fun pos => Matrix.gram ℝ (columns pos))
    (fun row col => (hcol row).inner ℝ (hcol col))
  have hpos := (Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ)
    (TransverseGramLine.frame_independent (hr.2 _ hb _ ht) jet.2.2)).det_pos
  apply (hgram.sqrt hpos.ne').congr_of_eventuallyEq
  have hmem : ∀ᶠ pos : Jet dim in 𝓝 jet, pos.1 ∈ ball (0 : Vec dim) 4 :=
    continuous_fst.continuousAt (isOpen_ball.mem_nhds hb)
  filter_upwards [hmem] with pos hposBase
  exact density_eq_frame ((ray_regular hp hr (point := (pos.1, pos.2.1)) hposBase).differentiableAt (by norm_num)) _

theorem slope_positive (hp : ContDiffOn ℝ 4 param (ball 0 4)) (hr : RegularRay param field)
    {jet : Jet dim} (hb : jet.1 ∈ ball (0 : Vec dim) 4) (ht : |jet.2.1| < 1 / 1024)
    (time : ℝ) (direction : Vec dim) (hne : direction ≠ 0) :
    0 < ⟪direction, slopeDerivative (flux param field time) jet direction⟫_ℝ := by
  let area := fun slope : Vec dim => density param field (jet.1, jet.2.1, slope)
  let linear := fderiv ℝ (ray param field) (jet.1, jet.2.1)
  have hinj : Function.Injective linear := hr.2 _ hb _ ht
  obtain ⟨constant, mixed, leading, hleading, heq⟩ := TransverseGramLine.det_line hinj jet.2.2 direction hne
  have good (along : ℝ) : 0 < constant + mixed * along + leading * along ^ 2 := by
    rw [← heq]
    exact (Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ) (TransverseGramLine.frame_independent hinj _)).det_pos
  have heqLine : (fun along : ℝ => area (jet.2.2 + along • direction)) =
      fun along : ℝ => Real.sqrt (constant + mixed * along + leading * along ^ 2) := by
    funext along
    exact (density_eq_frame ((ray_regular hp hr (point := (jet.1, jet.2.1)) hb).differentiableAt (by norm_num)) _).trans
      (congrArg Real.sqrt (heq along))
  have harea (slope : Vec dim) : ContDiffAt ℝ 2 area slope :=
    (density_regular hp hr (jet := (jet.1, jet.2.1, slope)) hb ht).comp
      (f := fun arg : Vec dim => (jet.1, jet.2.1, arg)) slope (by fun_prop)
  have hpos := PositiveQuadraticCurvature.sqrt_second_pos constant mixed leading hleading good
  rw [← heqLine, SlopeJetPartialRegularity.deriv_twice_line harea] at hpos
  simpa only [slopeDerivative, flux, fderiv_sub_const, area] using hpos

end Cartan.PhysicalSlopeRayDensity

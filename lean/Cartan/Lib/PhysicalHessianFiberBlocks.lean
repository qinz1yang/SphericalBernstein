import Cartan.Proof.physical_schauder_patch_ray_rank
import Cartan.Lib.TransverseSlopeGramHessian

noncomputable section

open Set InnerProductSpace
open scoped ContDiff

namespace Cartan.PhysicalHessianFiberBlocks

open DivergenceJets PhysicalSchauderAtlas PhysicalSchauderLinearJets TransverseSlopeGramHessian

variable {dim amb : ℕ} {Base Target : Type} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target]

abbrev FiberSite (Base : Type) (dim : ℕ) := Base × ℝ × Vec dim

def slopePart (func : FiberSite Base dim → Target) (site : FiberSite Base dim) :=
  fderiv ℝ (fun slope => func (site.1, site.2.1, slope)) site.2.2

def heightPart (func : FiberSite Base dim → Target) (site : FiberSite Base dim) :=
  fderiv ℝ (fun angle => func (site.1, angle, site.2.2)) site.2.1 1

def slopeGrad (func : FiberSite Base dim → ℝ) (site : FiberSite Base dim) :=
  gradient (fun slope => func (site.1, site.2.1, slope)) site.2.2

theorem slopePart_smooth {func : FiberSite Base dim → Target} {site : FiberSite Base dim}
    (regular : ContDiffAt ℝ ∞ func site) : ContDiffAt ℝ ∞ (slopePart func) site := by
  let insert := fun pair : FiberSite Base dim × Vec dim => (pair.1.1, pair.1.2.1, pair.2)
  have insertReg : ContDiff ℝ ∞ insert := by dsimp [insert]; fun_prop
  exact (regular.comp (f := insert) (site, site.2.2) insertReg.contDiffAt).fderiv
    (f := fun (args : FiberSite Base dim) slope => func (args.1, args.2.1, slope)) (g := fun (args : FiberSite Base dim) => args.2.2)
    (contDiffAt_snd.comp site contDiffAt_snd) (by simp)

theorem heightPart_smooth {func : FiberSite Base dim → Target} {site : FiberSite Base dim}
    (regular : ContDiffAt ℝ ∞ func site) : ContDiffAt ℝ ∞ (heightPart func) site := by
  let insert := fun pair : FiberSite Base dim × ℝ => (pair.1.1, pair.2, pair.1.2.2)
  have insertReg : ContDiff ℝ ∞ insert := by dsimp [insert]; fun_prop
  exact ((regular.comp (f := insert) (site, site.2.1) insertReg.contDiffAt).fderiv
    (f := fun (args : FiberSite Base dim) angle => func (args.1, angle, args.2.2)) (g := fun (args : FiberSite Base dim) => args.2.1)
    (contDiffAt_fst.comp site contDiffAt_snd) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

theorem slopeGrad_smooth {func : FiberSite Base dim → ℝ} {site : FiberSite Base dim}
    (regular : ContDiffAt ℝ ∞ func site) : ContDiffAt ℝ ∞ (slopeGrad func) site :=
  (toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp site (slopePart_smooth regular)

abbrev ChartData (dim amb : ℕ) := (Vec amb × Vec amb) × (Vec dim →L[ℝ] Vec amb) × (Vec dim →L[ℝ] Vec amb)

def chartData (chart normalField : Vec dim → Vec amb) (point : Vec dim) : ChartData dim amb :=
  ((chart point, normalField point), fderiv ℝ chart point, fderiv ℝ normalField point)

def rayFrame (data : ChartData dim amb) (angle : ℝ) : Frame dim amb :=
  (Real.cos angle • data.2.1 + Real.sin angle • data.2.2,
    Round.normalDirection data.1.1 data.1.2 angle)

def modelDensity (site : FiberSite (ChartData dim amb) dim) : ℝ :=
  TransverseSlopeGramHessian.area (rayFrame site.1 site.2.1) site.2.2

theorem horizontal_derivative {chart field : Vec dim → Vec amb} {point : Vec dim}
    (chartReg : DifferentiableAt ℝ chart point) (fieldReg : DifferentiableAt ℝ field point) (angle : ℝ) :
    fderiv ℝ (fun pos => Round.normalPoint (chart pos) (field pos) angle) point =
      Real.cos angle • fderiv ℝ chart point + Real.sin angle • fderiv ℝ field point :=
  ((chartReg.hasFDerivAt.const_smul (Real.cos angle)).add
    (fieldReg.hasFDerivAt.const_smul (Real.sin angle))).fderiv

theorem density_fiber_eq {chart : Vec dim → Vec amb} {normal : Vec amb → Vec amb} {point : Vec dim}
    (chartReg : DifferentiableAt ℝ chart point) (fieldReg : DifferentiableAt ℝ (normal ∘ chart) point) :
    (fun fiber : ℝ × Vec dim => density chart normal (point, fiber)) =
      fun fiber => modelDensity (chartData chart (normal ∘ chart) point, fiber) := by
  funext fiber
  dsimp only [density]
  have horizontal := horizontal_derivative chartReg fieldReg fiber.1
  simp only [Function.comp_apply] at horizontal
  rw [horizontal]
  rfl

theorem model_smooth {site : FiberSite (ChartData dim amb) dim}
    (rank : independent (rayFrame site.1 site.2.1)) : ContDiffAt ℝ ∞ modelDensity site := by
  have regular : ContDiff ℝ ∞ (fun args : FiberSite (ChartData dim amb) dim =>
      (rayFrame args.1 args.2.1, args.2.2)) := by dsimp [rayFrame, Round.normalDirection]; fun_prop
  exact (smooth_area rank site.2.2).comp (f := fun args : FiberSite (ChartData dim amb) dim =>
    (rayFrame args.1 args.2.1, args.2.2)) site regular.contDiffAt

theorem patch_fiber_blocks {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal)
    (patch : Patch (dim + 4) (dim + 6) (PhysicalDistanceSchauder.centerSet dim center)) :
    let integrand := density patch.chart normal
    ContDiffOn ℝ 2 (slopePart (slopeGrad integrand)) (openJets (dim + 4)) ∧
    ContDiffOn ℝ 2 (heightPart (slopeGrad integrand)) (openJets (dim + 4)) ∧
    ContDiffOn ℝ 2 (heightPart (heightPart integrand)) (openJets (dim + 4)) ∧
    ContDiffOn ℝ 2 integrand (openJets (dim + 4)) := by
  let siteData := fun jet : Jet (dim + 4) => (chartData patch.chart (normal ∘ patch.chart) jet.1, jet.2)
  obtain ⟨normalReg, rank⟩ := Proof.physical_schauder_patch_ray_rank dim center normal tube patch
  have dataAt (jet : Jet (dim + 4)) (member : jet ∈ openJets (dim + 4)) :
      ContDiffAt ℝ 2 siteData jet := by
    have atBase := Metric.isOpen_ball.mem_nhds member.1
    have chartReg := patch.regular.contDiffAt atBase
    have fieldReg := normalReg.contDiffAt atBase
    have reg : ContDiffAt ℝ 2 (chartData patch.chart (normal ∘ patch.chart)) jet.1 :=
      ((chartReg.of_le (by decide)).prodMk (fieldReg.of_le (by decide))).prodMk
        ((chartReg.fderiv_right (by decide)).prodMk (fieldReg.fderiv_right (by decide)))
    exact (reg.comp jet contDiffAt_fst).prodMk contDiffAt_snd
  have smooth (jet : Jet (dim + 4)) (member : jet ∈ openJets (dim + 4)) :
      ContDiffAt ℝ ∞ modelDensity (siteData jet) := by
    apply model_smooth
    have atBase := Metric.isOpen_ball.mem_nhds member.1
    have chartReg := (patch.regular.contDiffAt atBase).differentiableAt (by decide)
    have fieldReg := (normalReg.contDiffAt atBase).differentiableAt (by decide)
    have independentFrame := rank jet.1 member.1 jet.2.1 member.2.1
    unfold rankAt at independentFrame
    have horizontal := horizontal_derivative chartReg fieldReg jet.2.1
    simp only [Function.comp_apply] at horizontal
    rw [horizontal] at independentFrame
    exact independentFrame
  have fiberEq (point : Vec (dim + 4)) (member : point ∈ ball (dim + 4) 3) :=
    density_fiber_eq ((patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds member)).differentiableAt (by decide))
      (normal := normal) ((normalReg.contDiffAt (Metric.isOpen_ball.mem_nhds member)).differentiableAt (by decide))
  have pull {Out : Type} [NormedAddCommGroup Out] [NormedSpace ℝ Out]
      {func : FiberSite (ChartData (dim + 4) (dim + 6)) (dim + 4) → Out}
      (reg : ∀ jet ∈ openJets (dim + 4), ContDiffAt ℝ ∞ func (siteData jet)) :
      ContDiffOn ℝ 2 (func ∘ siteData) (openJets (dim + 4)) := fun jet member =>
    (((reg jet member).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).comp jet (dataAt jet member)).contDiffWithinAt
  have equal (jet : Jet (dim + 4)) (member : jet ∈ openJets (dim + 4)) (angle : ℝ) (slope : Vec (dim + 4)) :=
    congrFun (fiberEq jet.1 member.1) (angle, slope)
  refine ⟨(pull fun jet member => slopePart_smooth (slopeGrad_smooth (smooth jet member))).congr ?_,
    (pull fun jet member => heightPart_smooth (slopeGrad_smooth (smooth jet member))).congr ?_,
    (pull fun jet member => heightPart_smooth (heightPart_smooth (smooth jet member))).congr ?_,
    (pull smooth).congr ?_⟩
  all_goals
    intro jet member
    dsimp only [slopePart, heightPart, slopeGrad, Function.comp_apply, siteData]
    simp_rw [equal jet member]

end Cartan.PhysicalHessianFiberBlocks

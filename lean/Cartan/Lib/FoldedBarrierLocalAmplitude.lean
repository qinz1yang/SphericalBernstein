import Cartan.Lib.FoldedBarrierWallRatio
import Cartan.Lib.FoldedSixJetInverseChart
import Cartan.Lib.FoldedBarrierParametricEuler
import Cartan.Lib.FoldedBindingBarrierCapTransfer

noncomputable section

namespace Cartan.FoldedBarrierLocalAmplitude

open Set Filter Function Topology Folded FoldedSquareTube FoldedSixJetRowChart FoldedSixJetInverseChart
open FoldedHessianMeridianJet FoldedBarrierRawEuler FoldedBarrierParametricEuler FoldedParametricContactDensity
open FoldedBarrierFittedRegularity FoldedBindingBarrierCapTransfer FoldedContactDensitySmoothEval

abbrev Place := (ℝ × ℝ) × ℝ
abbrev Positioned := (Parameter × (ℝ × ℝ)) × ℝ

def eulerArg (p : Positioned) : Argument Parameter := ((p.1.1,p.1.2.2),(p.1.2.1,p.2))
def associate (p : Parameter × Place) : Positioned := ((p.1,p.2.1),p.2.2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem local_model {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) (chart : FittedChart data param)
    (cylinder : CylinderBounds data param) {place : Place} (hl : place.2 ∈ Icc (0 : ℝ) wall)
    (ha : |place.1.2| ≤ 1 / 2 ^ 20) :
    ∃ coeff : Parameter × Place → ℝ, ContinuousAt coeff (0,place) ∧
      ∀ᶠ p : Parameter × Place in 𝓝 (0,place), RadialDescent (sectionAt data param p.1) → p.2.2 ∈ Ioo 0 wall →
        HasDerivAt (traceAt (points data param p.1) param p.2.1.1 p.2.2) (coeff p) p.2.1.2 := by
  let site := (place.1.1,place.2)
  let origin := associate (0,place)
  let ref := angularSlice data param
  obtain ⟨field, hs, germs⟩ := local_chart tube desc (site := site) (chamber_mem hl)
  have zeroDescent : RadialDescent (sectionAt data param 0) := by simpa only [sectionAt, rowsAt_zero] using desc
  have zeroGerm := germs.self_of_nhds zeroDescent
  change uncurry (fiberField field 0) =ᶠ[𝓝 site] uncurry (points data param 0) at zeroGerm
  rw [points_zero] at zeroGerm
  have vEq : derivAxis 1 (fiberField field 0) site.1 site.2 = derivAxis 1 ref site.1 site.2 :=
    (axis_germ zeroGerm 1).self_of_nhds
  have frame : regularFrame field (0,site) := by
    change crossVec (field (0,site)) (derivAxis 1 (fiberField field 0) site.1 site.2) ≠ 0
    rw [vEq, show field (0,site) = ref site.1 site.2 from zeroGerm.self_of_nhds]
    exact cross_ne tube chart _ (chamber_mem hl)
  have verticalGerm (angle : ℝ) : uncurry (fun t z => parallelSlice (fiberField field 0) t z angle) =ᶠ[𝓝 site]
      uncurry (fun t z => parallelSlice ref t z angle) := by
    filter_upwards [zeroGerm, FoldedContactTraceLocality.normal_germ zeroGerm] with pos eqn neq
    exact congrArg₂ (· + ·) (congrArg (Real.cos angle • ·) eqn) (congrArg (Real.sin angle • ·) neq)
  have imm : Immersed field (eulerArg origin) := by
    let angle := trial place.1.2 site.1 site.2
    let slope := derivAxis 1 (trial place.1.2) site.1 site.2
    have dEq : deriv (fun z => parallelSlice (fiberField field 0) site.1 z angle) site.2 =
        deriv (fun z => parallelSlice ref site.1 z angle) site.2 := (axis_germ (verticalGerm angle) 1).self_of_nhds
    have pEq : parallelSlice (fiberField field 0) site.1 site.2 = parallelSlice ref site.1 site.2 := funext fun a =>
      (verticalGerm a).self_of_nhds
    change angularColumn (fiberField field 0) site angle slope ≠ 0
    unfold angularColumn
    rw [dEq, pEq]
    exact column_ne hp tube chart cylinder site.1 hl (trial_small ha _ _) slope
  have nr := numerator_regular (arg := eulerArg origin) hp hs frame imm
  let family := fun (p : Positioned) amp => numerator (fiberField field p.1.1) param (trial amp) (p.1.2.1,p.2)
  let top := fun p : Positioned => deriv (family p) p.1.2.2
  let bottom := fun p : Positioned => mass (fiberField field p.1.1) param (p.1.2.1,p.2)
  let input := fun p : Positioned × ℝ => ((p.1.1.1,p.2),(p.1.1.2.1,p.1.2))
  have inputReg : ContDiffAt ℝ 2 input (origin,place.1.2) := by dsimp [input]; fun_prop
  have ns : ContDiffAt ℝ 2 (uncurry family) (origin,place.1.2) := nr.comp (f := input) (origin,place.1.2) inputReg
  have ts : ContDiffAt ℝ 1 top origin := (ns.fderiv_succ (m := 1) (g := fun p : Positioned => p.1.2.2) (by fun_prop)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have tanNe : derivAxis 1 (fiberField field 0) site.1 site.2 ≠ 0 := by
    rw [vEq]; exact norm_pos_iff.mp (FoldedHessianMeridianCharts.fitted_length (site := site) chart (chamber_mem hl))
  have ds : ContDiffAt ℝ 1 bottom origin := (mass_regular hp hs tanNe).comp
    (f := fun p : Positioned => (p.1.1,(p.1.2.1,p.2))) origin (by fun_prop)
  let coeffBase : Parameter × (ℝ × ℝ) := (0,place.1)
  have lower : ∀ᶠ z in 𝓝[Ioo 0 wall] place.2,
      (timeWeight param place.1.1 / timeRate param place.1.1 / 4096) * Real.cos (3 * z) ≤ bottom (coeffBase,z) := by
    have inc : ContinuousAt (fun z : ℝ => (place.1.1,z)) place.2 := by fun_prop
    have localGerms : ∀ᶠ z in 𝓝 place.2, uncurry (fiberField field 0) =ᶠ[𝓝 (place.1.1,z)] uncurry ref :=
      inc.tendsto (eventually_eventually_nhds.mpr zeroGerm)
    filter_upwards [localGerms.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h hz
    rw [show bottom (coeffBase,z) = mass ref param (place.1.1,z) from (local_eq param h).1]
    exact mass_lower hp tube hz
  have dzero : place.2 = wall → bottom (coeffBase,wall) = 0 := by
    intro wallEq
    rw [← wallEq]
    have same := (local_eq param zeroGerm).1
    change mass (fiberField field 0) param site = 0
    rw [same, ← FoldedFittedCenterHessian.fitted_slice data param]
    change mass _ param (place.1.1,place.2) = 0
    rw [wallEq]; exact mass_zero (reflects_round data (fittedRows data param)) param place.1.1
  obtain ⟨ratio, rc, agrees⟩ := FoldedBarrierWallRatio.continuous_ratio (center := coeffBase) hl
    (div_pos (weight_pos hp place.1.1) (by norm_num : (0 : ℝ) < 4096)) ts ds lower dzero
  have ass : ContinuousAt associate (0,place) := by unfold associate; fun_prop
  refine ⟨ratio ∘ associate, rc.comp (f := associate) ass, ?_⟩
  let motion := fun p : Positioned => (p.1.1,(p.1.2.1,p.2))
  have inc : ContinuousAt motion origin := by dsimp [motion]; fun_prop
  have near := inc.tendsto germs
  have wallGerms : ∀ᶠ p : Positioned in 𝓝 origin, place.2 = wall → RadialDescent (sectionAt data param p.1.1) →
      uncurry (fiberField field p.1.1) =ᶠ[𝓝 (p.1.2.1,wall)] uncurry (points data param p.1.1) := by
    by_cases hw : place.2 = wall
    · have move : ContinuousAt (fun p : Positioned => (p.1.1,(p.1.2.1,place.2))) origin := by fun_prop
      filter_upwards [move.tendsto germs] with p h _ allowed
      rw [← hw]; exact h allowed
    · exact Eventually.of_forall fun _ eqn => (hw eqn).elim
  have evalCont : ContinuousAt (fun p : Positioned => (p,p.1.2.2)) origin := by fun_prop
  have allNear : ∀ᶠ p : Positioned in 𝓝 origin, RadialDescent (sectionAt data param p.1.1) → p.2 ∈ Ioo 0 wall →
      HasDerivAt (traceAt (points data param p.1.1) param p.1.2.1 p.2) (ratio p) p.1.2.2 := by
    filter_upwards [near, wallGerms, evalCont.tendsto (ns.eventually (by decide))] with p h hw smooth allowed valid
    have eqn := local_eq param (h allowed)
    let pts := points data param p.1.1
    let loc := (p.1.2.1,p.2)
    have same (amp : ℝ) : family p amp = numerator pts param (trial amp) loc := eqn.2 _
    have wallValues (meets : place.2 = wall) : top (p.1,wall) = 0 ∧ bottom (p.1,wall) = 0 := by
      have wallEq := local_eq param (hw meets allowed)
      have reflects := reflects_round data (rowsAt data param p.1.1)
      have zero (amp : ℝ) : family (p.1,wall) amp = 0 := (wallEq.2 _).trans (numerator_zero reflects param p.1.2.1 amp)
      refine ⟨?_,wallEq.1.trans (mass_zero reflects param p.1.2.1)⟩
      change deriv (family (p.1,wall)) _ = 0
      rw [show family (p.1,wall) = fun _ => 0 from funext zero, deriv_const]
    change ContDiffAt ℝ 2 (uncurry family) (p,p.1.2.2) at smooth
    have hd : DifferentiableAt ℝ (family p) p.1.2.2 := (smooth.differentiableAt (by decide)).comp
      (f := fun a => (p,a)) p.1.2.2 (by fun_prop)
    have formula : traceAt pts param loc.1 loc.2 = fun a => family p a / bottom p := by
      funext a
      exact (trace_eq (site := loc) (trial a) (label_cos valid).ne').trans
        (congrArg₂ (· / ·) (same a).symm eqn.1.symm)
    change HasDerivAt (traceAt pts param loc.1 loc.2) (ratio p) _
    rw [formula, agrees p valid wallValues]
    exact hd.hasDerivAt.div_const _
  exact ass.tendsto allNear

end Cartan.FoldedBarrierLocalAmplitude

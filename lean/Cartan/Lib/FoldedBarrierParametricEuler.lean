import Cartan.Lib.FoldedParametricContactDensity
import Cartan.Lib.FoldedBarrierRawEuler
import Cartan.Lib.FoldedContactTraceLocality

noncomputable section

namespace Cartan.FoldedBarrierParametricEuler

open Set Function Filter Topology FoldedHessianMeridianJet FoldedBarrierRawEuler FoldedParametricContactDensity
open FoldedContactDensitySmoothEval

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]

abbrev Argument (Base : Type*) := (Base × ℝ) × FoldedBarrierRawEuler.Site

abbrev trialValue (arg : Argument Base) := trial arg.1.2 arg.2.1 arg.2.2
abbrev trialSlope (axis : Fin 2) (arg : Argument Base) := derivAxis axis (trial arg.1.2) arg.2.1 arg.2.2

theorem trial_smooth {arg : Argument Base} : ContDiffAt ℝ 4 trialValue arg := by
  change ContDiffAt ℝ 4 (fun p : Argument Base => p.1.2 * (1 + 5 * Real.sin (3 * p.2.2) - Real.sin (3 * p.2.2) ^ 2)) arg
  fun_prop

theorem trialSlope_smooth {arg : Argument Base} (axis : Fin 2) : ContDiffAt ℝ 4 (trialSlope axis) arg := by
  let field := fun point : ℝ × FoldedBarrierRawEuler.Site => trial point.1 point.2.1 point.2.2
  have hs : ContDiffAt ℝ 5 field (arg.1.2,arg.2) := by dsimp [field, trial, FoldedBindingBarrierComparison.shape]; fun_prop
  exact (axis_joint (order := 4) axis hs).comp (f := fun p : Argument Base => (p.1.2,p.2)) arg (by fun_prop)

abbrev Immersed (field : Base × FoldedBarrierRawEuler.Site → Vec 3) (arg : Argument Base) :=
  angularColumn (fiberField field arg.1.1) arg.2 (trialValue arg) (trialSlope 1 arg) ≠ 0

private theorem partial_regular {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {func : Space → ℝ → ℝ} {atValue : Space → ℝ} {site : Space}
    (smooth : ContDiffAt ℝ 4 (uncurry func) (site,atValue site)) (input : ContDiffAt ℝ 4 atValue site) :
    ContDiffAt ℝ 3 (fun arg => deriv (func arg) (atValue arg)) site :=
  (smooth.fderiv_succ (m := 3) (input.of_le (by decide))).clm_apply (contDiffAt_const (c := (1 : ℝ)))

set_option maxRecDepth 5000 in
theorem numerator_regular {field : Base × FoldedBarrierRawEuler.Site → Vec 3} {param : ℝ} (hp : 0 < param) {arg : Argument Base}
    (smooth : ContDiffAt ℝ 6 field (arg.1.1,arg.2)) (frame : regularFrame field (arg.1.1,arg.2)) (imm : Immersed field arg) :
    ContDiffAt ℝ 2 (fun p : Argument Base => numerator (fiberField field p.1.1) param (trial p.1.2) p.2) arg := by
  let mom (slot : Fin 3) := fun p : Argument Base =>
    ![directTerm, radialMomentum, angularMomentum] slot (fiberField field p.1.1) param (trial p.1.2) p.2.1 p.2.2
  have regs (slot : Fin 3) : ContDiffAt ℝ 3 (mom slot) arg := by
    let coord (idx : Fin 3) := (![trialValue, trialSlope 0, trialSlope 1] : Fin 3 → Argument Base → ℝ) idx
    have cs (idx : Fin 3) : ContDiffAt ℝ 4 (coord idx) arg := by
      fin_cases idx
      · exact trial_smooth (arg := arg)
      · exact trialSlope_smooth (arg := arg) 0
      · exact trialSlope_smooth (arg := arg) 1
    let input (idx : Fin 3) := fun p : Argument Base × ℝ => if idx = slot then p.2 else coord idx p.1
    let origin := (arg,coord slot arg)
    have ins (idx : Fin 3) : ContDiffAt ℝ 4 (input idx) origin := by
      by_cases h : idx = slot
      · simpa only [input, h, ite_true] using (contDiffAt_snd : ContDiffAt ℝ 4 Prod.snd origin)
      · simpa only [input, h, ite_false, Function.comp_def] using (cs idx).comp (f := Prod.fst) origin contDiffAt_fst
    have rm (idx : Fin 3) : input idx origin = coord idx arg := by by_cases h : idx = slot <;> simp [input, origin, h]
    let family := fun (p : Argument Base) (value : ℝ) => contactDensity (fiberField field p.1.1) param p.2.1 p.2.2
      (input 0 (p,value)) (input 1 (p,value)) (input 2 (p,value))
    have hs : ContDiffAt ℝ 4 (uncurry family) origin := by
      apply regular (base := fun p : Argument Base × ℝ => p.1.1.1) (site := fun p => p.1.2)
        hp (by fun_prop) (by fun_prop) (ins 0) (ins 1) (ins 2) smooth frame
      rw [rm, rm]; exact imm
    have hd := partial_regular hs (cs slot)
    fin_cases slot <;> exact hd
  have dx := axis_joint (order := 2) (field := mom 1) 0 (regs 1)
  have dz := axis_joint (order := 2) (field := mom 2) 1 (regs 2)
  exact (dx.add dz).sub ((regs 0).of_le (by decide))

theorem mass_regular {field : Base × FoldedBarrierRawEuler.Site → Vec 3} {param : ℝ} (hp : 0 < param)
    {arg : Base × FoldedBarrierRawEuler.Site} (smooth : ContDiffAt ℝ 6 field arg)
    (immersed : derivAxis 1 (fiberField field arg.1) arg.2.1 arg.2.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun p : Base × FoldedBarrierRawEuler.Site => mass (fiberField field p.1) param p.2) arg := by
  have tan := axis_joint (order := 1) 1 (smooth.of_le (by decide))
  have wt := ((weight_regular hp arg.2.1).of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).comp
    (f := fun p : Base × FoldedBarrierRawEuler.Site => p.2.1) arg (by fun_prop)
  have coords := (contDiffAt_piLp 2).mp (smooth.of_le (show (1 : WithTop ℕ∞) ≤ 6 by decide))
  have gaps (idx : Fin 3) : ContDiffAt ℝ 1 (fun p => sliceGap (field p) idx) arg := by
    fin_cases idx
    · exact coords 0
    · exact (coords 0).add (contDiffAt_const.mul (coords 1))
    · exact (coords 0).sub (contDiffAt_const.mul (coords 1))
  simp only [mass, Fin.prod_univ_three]
  exact wt.mul ((tan.norm ℝ immersed).mul (((gaps 0).mul (gaps 1)).mul (gaps 2)))

theorem local_eq {actual ref : Field (Vec 3)} {site : FoldedBarrierRawEuler.Site} (param : ℝ)
    (germ : uncurry actual =ᶠ[𝓝 site] uncurry ref) : mass actual param site = mass ref param site ∧
    ∀ height : Field ℝ, numerator actual param height site = numerator ref param height site := by
  have eqn := FoldedContactTraceLocality.density_germ param germ
  constructor
  · have vel := (axis_germ germ 1).self_of_nhds
    simp only [mass, show derivAxis 1 actual site.1 site.2 = _ from vel,
      show actual site.1 site.2 = _ from germ.self_of_nhds, uncurry]
  · intro height
    have rx : uncurry (radialMomentum actual param height) =ᶠ[𝓝 site] uncurry (radialMomentum ref param height) := by
      filter_upwards [eqn] with point h; simp only [uncurry, radialMomentum, h]
    have az : uncurry (angularMomentum actual param height) =ᶠ[𝓝 site] uncurry (angularMomentum ref param height) := by
      filter_upwards [eqn] with point h; simp only [uncurry, angularMomentum, h]
    have dx := (axis_germ rx 0).self_of_nhds
    have dz := (axis_germ az 1).self_of_nhds
    dsimp only [uncurry] at dx dz
    simp only [numerator, dx, dz, directTerm, eqn.self_of_nhds]

end Cartan.FoldedBarrierParametricEuler

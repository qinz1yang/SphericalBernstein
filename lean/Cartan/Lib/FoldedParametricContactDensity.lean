import Cartan.Lib.FoldedHessianMeridianJet
import Cartan.Lib.FoldedContactDensitySmoothEval
import Cartan.Lib.FoldedMeridianFrenet

noncomputable section

namespace Cartan.FoldedParametricContactDensity

open Set Function FoldedHessianMeridianJet FoldedContactDensitySmoothEval
open scoped InnerProductSpace

variable {Base Space : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Space] [NormedSpace ℝ Space]

def regularFrame (field : Base × Site → Vec 3) (point : Base × Site) : Prop :=
  crossVec (field point) (derivAxis 1 (fiberField field point.1) point.2.1 point.2.2) ≠ 0

theorem weight_regular {param : ℝ} (hp : 0 < param) (time : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun arg => timeWeight param arg / timeRate param arg) time := by
  have rate : ContDiffAt ℝ (⊤ : ℕ∞) (timeRate param) time := by unfold timeRate; fun_prop (disch := positivity)
  apply ContDiffAt.div _ rate (by unfold timeRate; positivity)
  unfold timeWeight
  simp only [ite_eq_right hp.ne']
  apply ContDiffAt.mul (by fun_prop)
  apply ContDiffAt.rpow_const_of_ne (by fun_prop)
  dsimp
  positivity

theorem normal_regular {field : Base × Site → Vec 3} {point : Base × Site}
    (smooth : ContDiffAt ℝ 6 field point) (nonzero : regularFrame field point) :
    ContDiffAt ℝ 5 (fun arg : Base × Site => sliceNormal (fiberField field arg.1) arg.2.1 arg.2.2) point := by
  apply SquareRoundSpatialModel.direction_regular (vec := fun arg : Base × Site => crossVec (field arg)
    (derivAxis 1 (fiberField field arg.1) arg.2.1 arg.2.2)) _ nonzero
  have hc : ContDiffAt ℝ 5 (fun arg : Vec 3 × Vec 3 => crossVec arg.1 arg.2)
      (field point, derivAxis 1 (fiberField field point.1) point.2.1 point.2.2) :=
    (FoldedMeridianFrenet.cross_smooth contDiffAt_fst contDiffAt_snd).of_le (by simp)
  exact hc.comp (f := fun arg => (field arg, derivAxis 1 (fiberField field arg.1) arg.2.1 arg.2.2)) point
    ((smooth.of_le (show (5 : WithTop ℕ∞) ≤ 6 by decide)).prodMk (axis_joint (order := 5) 1 smooth))

set_option maxRecDepth 4000 in
theorem regular {field : Base × Site → Vec 3} {param : ℝ} (hp : 0 < param) {origin : Space}
    {base : Space → Base} {site : Space → Site} {angle radial angular : Space → ℝ}
    (bs : ContDiffAt ℝ 4 base origin) (ss : ContDiffAt ℝ 4 site origin) (hs : ContDiffAt ℝ 4 angle origin)
    (rx : ContDiffAt ℝ 4 radial origin) (az : ContDiffAt ℝ 4 angular origin)
    (smooth : ContDiffAt ℝ 6 field (base origin,site origin)) (frame : regularFrame field (base origin,site origin))
    (immersion : angularColumn (fiberField field (base origin)) (site origin) (angle origin) (angular origin) ≠ 0) :
    ContDiffAt ℝ 4 (fun arg => contactDensity (fiberField field (base arg)) param (site arg).1 (site arg).2
      (angle arg) (radial arg) (angular arg)) origin := by
  let normal := fun arg : Base × Site => sliceNormal (fiberField field arg.1) arg.2.1 arg.2.2
  let surface := fun arg : (Base × ℝ) × Site => parallelSlice (fiberField field arg.1.1) arg.2.1 arg.2.2 arg.1.2
  let lift := fun arg => ((base arg,angle arg),site arg)
  let args := fun arg : (Base × ℝ) × Site => (arg.1.1,arg.2)
  have hargs : ContDiffAt ℝ 5 args (lift origin) := by dsimp [args]; fun_prop
  have as : ContDiffAt ℝ 5 (fun arg : (Base × ℝ) × Site => arg.1.2) (lift origin) := by fun_prop
  have ns : ContDiffAt ℝ 5 normal (base origin,site origin) := normal_regular smooth frame
  have pos : ContDiffAt ℝ 5 (fun arg => field (args arg)) (lift origin) := (smooth.of_le (show (5 : WithTop ℕ∞) ≤ 6 by decide)).comp (f := args) (lift origin) hargs
  have nor : ContDiffAt ℝ 5 (fun arg => normal (args arg)) (lift origin) := ns.comp (f := args) (lift origin) hargs
  have sur : ContDiffAt ℝ 5 surface (lift origin) := (as.cos.smul pos).add (as.sin.smul nor)
  have ls : ContDiffAt ℝ 4 lift origin := (bs.prodMk hs).prodMk ss
  let surfAt := fun arg => surface (lift arg)
  have sc : ContDiffAt ℝ 4 surfAt origin := (sur.of_le (show (4 : WithTop ℕ∞) ≤ 5 by decide)).comp origin ls
  let column := fun (axis : Fin 2) arg => derivAxis axis (fiberField surface (base arg,angle arg)) (site arg).1 (site arg).2
  have ps (axis : Fin 2) : ContDiffAt ℝ 4 (column axis) origin := (axis_joint (order := 4) axis sur).comp origin ls
  let ray := fun arg => deriv (parallelSlice (fiberField field (base arg)) (site arg).1 (site arg).2) (angle arg)
  have rayEq (arg : Space) : ray arg = (-Real.sin (angle arg)) • field (base arg,site arg) + Real.cos (angle arg) • normal (base arg,site arg) :=
    (((Real.hasDerivAt_cos _).smul_const _).add ((Real.hasDerivAt_sin _).smul_const _)).deriv
  have rayReg : ContDiffAt ℝ 4 ray origin := by
    rw [funext rayEq]
    exact (hs.sin.neg.smul ((smooth.of_le (show (4 : WithTop ℕ∞) ≤ 6 by decide)).comp (f := fun arg => (base arg,site arg)) origin (bs.prodMk ss))).add
      (hs.cos.smul ((ns.of_le (show (4 : WithTop ℕ∞) ≤ 5 by decide)).comp (f := fun arg => (base arg,site arg)) origin (bs.prodMk ss)))
  let vel := fun arg => timeRate param (site arg).1 • (column 0 arg + radial arg • ray arg)
  let tan := fun arg => column 1 arg + angular arg • ray arg
  have rate : ContDiffAt ℝ 4 (timeRate param) (site origin).1 := by unfold timeRate; fun_prop (disch := positivity)
  have vs : ContDiffAt ℝ 4 vel origin := (rate.comp origin ss.fst).smul ((ps 0).add (rx.smul rayReg))
  have ts : ContDiffAt ℝ 4 tan origin := (ps 1).add (az.smul rayReg)
  have area := ((contDiffAt_const (c := (1 : ℝ))).add (vs.norm_sq ℝ)).mul (ts.norm_sq ℝ) |>.sub ((vs.inner ℝ ts).pow 2)
  have positive : 0 < (1 + ‖vel origin‖ ^ 2) * ‖tan origin‖ ^ 2 - ⟪vel origin,tan origin⟫_ℝ ^ 2 := by
    have bound := real_inner_mul_inner_self_le (vel origin) (tan origin)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at bound
    have tn : tan origin ≠ 0 := immersion
    nlinarith only [bound, sq_pos_of_pos (norm_pos_iff.mpr tn)]
  have gaps (idx : Fin 3) : ContDiffAt ℝ 4 (fun arg => sliceGap (surfAt arg) idx) origin := by
    have slots := (contDiffAt_piLp 2).mp sc
    fin_cases idx
    · exact slots 0
    · exact (slots 0).add (contDiffAt_const.mul (slots 1))
    · exact (slots 0).sub (contDiffAt_const.mul (slots 1))
  change ContDiffAt ℝ 4 (fun arg => timeWeight param (site arg).1 / timeRate param (site arg).1 *
    √((1 + ‖vel arg‖ ^ 2) * ‖tan arg‖ ^ 2 - ⟪vel arg, tan arg⟫_ℝ ^ 2) * ∏ idx, sliceGap (surfAt arg) idx) origin
  simp only [Fin.prod_univ_three]
  exact ((((weight_regular hp _).of_le (show (4 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).comp (f := fun arg => (site arg).1) origin ss.fst).mul
    (area.sqrt positive.ne')).mul (((gaps 0).mul (gaps 1)).mul (gaps 2))

end Cartan.FoldedParametricContactDensity

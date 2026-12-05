import Cartan.Lib.FoldedContactEulerGerms
import Cartan.Lib.FoldedContactDensitySmoothEval

noncomputable section

namespace Cartan.FoldedEulerNumeratorRegularity

open Set Filter Topology FoldedHessianMeridianJet FoldedContactEulerGerms
open scoped InnerProductSpace ContDiff

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]

abbrev Point (Base : Type*) := (Base × ℝ) × Site
abbrev Jet := ℝ × ℝ × ℝ

def radialTrial (shape : ℝ → ℝ) (amp : ℝ) : Field ℝ := fun time _ => amp * shape time

theorem radial_partial (shape : ℝ → ℝ) (amp time label : ℝ) :
    derivAxis 0 (radialTrial shape amp) time label = amp * deriv shape time :=
  deriv_const_mul_field amp

@[simp] theorem angular_partial (shape : ℝ → ℝ) (amp time label : ℝ) :
    derivAxis 1 (radialTrial shape amp) time label = 0 := deriv_const ..

def raw (field : Base × Site → Vec 3) (param : ℝ) (shape : ℝ → ℝ) (pos : Point Base) :=
  numerator (fiberField field pos.1.1) param (radialTrial shape pos.1.2) pos.2.1 pos.2.2

def baseMass (field : Base × Site → Vec 3) (param : ℝ) (pos : Base × Site) :=
  mass (fiberField field pos.1) param pos.2.1 pos.2.2

def regularCross (field : Base × Site → Vec 3) (pos : Base × Site) :=
  crossVec (field pos) (derivAxis 1 (fiberField field pos.1) pos.2.1 pos.2.2) ≠ 0

theorem weight_regular {param : ℝ} (hp : 0 < param) (time : ℝ) :
    ContDiffAt ℝ ∞ (fun arg => timeWeight param arg / timeRate param arg) time := by
  have weight : ContDiffAt ℝ ∞ (timeWeight param) time := by
    unfold timeWeight; simp only [ite_eq_right hp.ne']
    apply ContDiffAt.mul (by fun_prop)
    apply ContDiffAt.rpow_const_of_ne (by fun_prop)
    dsimp; positivity
  exact weight.div (by unfold timeRate; fun_prop (disch := positivity)) (by unfold timeRate; positivity)

private theorem gap_regular {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {order : WithTop ℕ∞} {fn : Space → Vec 3} {origin : Space} (regular : ContDiffAt ℝ order fn origin)
    (index : Fin 3) : ContDiffAt ℝ order (fun arg => sliceGap (fn arg) index) origin := by
  have coord := (contDiffAt_piLp 2).mp regular
  fin_cases index
  · exact coord 0
  · exact (coord 0).add (contDiffAt_const.mul (coord 1))
  · exact (coord 0).sub (contDiffAt_const.mul (coord 1))

theorem mass_regular {field : Base × Site → Vec 3} {pos : Base × Site} {param : ℝ} (hp : 0 < param)
    (smooth : ContDiffAt ℝ 6 field pos) (cross : regularCross field pos) : ContDiffAt ℝ 1 (baseMass field param) pos := by
  have nz : derivAxis 1 (fiberField field pos.1) pos.2.1 pos.2.2 ≠ 0 := by
    intro eqn; apply cross; simp [eqn,crossVec]
  have tangent := axis_joint (order := 1) 1 (smooth.of_le (by decide))
  have weight := ((weight_regular hp pos.2.1).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).comp pos
    (f := fun arg : Base × Site => arg.2.1) (by fun_prop)
  unfold baseMass mass
  simp only [Fin.prod_univ_three]
  exact (weight.mul (tangent.norm ℝ nz)).mul (((gap_regular (smooth.of_le (by decide)) 0).mul
    (gap_regular (smooth.of_le (by decide)) 1)).mul (gap_regular (smooth.of_le (by decide)) 2))

def column (field : Base × Site → Vec 3) (pos : Base × Site) (height angular : ℝ) :=
  let pts := fiberField field pos.1
  derivAxis 1 (fun time label => parallelSlice pts time label height) pos.2.1 pos.2.2 +
    angular • deriv (parallelSlice pts pos.2.1 pos.2.2) height

private abbrev lag (field : Base × Site → Vec 3) (param : ℝ) (arg : (Base × Site) × Jet) :=
  contactDensity (fiberField field arg.1.1) param arg.1.2.1 arg.1.2.2 arg.2.1 arg.2.2.1 arg.2.2.2

private theorem lag_regular {field : Base × Site → Vec 3} {param : ℝ} (hp : 0 < param) {pos : Base × Site} {jet : Jet}
    (smooth : ContDiffAt ℝ 6 field pos) (cross : regularCross field pos) (nonzero : column field pos jet.1 jet.2.2 ≠ 0) :
    ContDiffAt ℝ 4 (lag field param) (pos,jet) := by
  let normal := fun arg : Base × Site => sliceNormal (fiberField field arg.1) arg.2.1 arg.2.2
  have ang := axis_joint (order := 5) 1 smooth
  have normalSmooth : ContDiffAt ℝ 5 normal pos := by
    apply SquareRoundSpatialModel.direction_regular (site := pos) (vec := fun arg => crossVec (field arg)
      (derivAxis 1 (fiberField field arg.1) arg.2.1 arg.2.2)) _ cross
    have coords := (contDiffAt_piLp 2).mp (smooth.of_le (show (5 : WithTop ℕ∞) ≤ 6 by decide))
    have rate := (contDiffAt_piLp 2).mp ang
    apply (contDiffAt_piLp 2).mpr
    intro index; fin_cases index <;> apply ContDiffAt.sub <;> exact (coords _).mul (rate _)
  let surface := fun arg : Point Base => parallelSlice (fiberField field arg.1.1) arg.2.1 arg.2.2 arg.1.2
  let base : Point Base := ((pos.1,jet.1),pos.2)
  let loc := fun arg : Point Base => (arg.1.1,arg.2)
  have locS : ContDiffAt ℝ 5 loc base := by dsimp [loc]; fun_prop
  have heightS : ContDiffAt ℝ 5 (fun arg : Point Base => arg.1.2) base := by fun_prop
  have surf : ContDiffAt ℝ 5 surface base :=
    (heightS.cos.smul ((smooth.of_le (by decide)).comp (f := loc) base locS)).add
      (heightS.sin.smul (normalSmooth.comp (f := loc) base locS))
  let origin := (pos,jet)
  let pull := fun arg : (Base × Site) × Jet => ((arg.1.1,arg.2.1),arg.1.2)
  have ps : ContDiffAt ℝ 4 pull origin := by dsimp [pull]; fun_prop
  have timeS := (axis_joint (order := 4) 0 surf).comp (f := pull) origin ps
  have angleS := (axis_joint (order := 4) 1 surf).comp (f := pull) origin ps
  let vert := fun arg : (Base × Site) × Jet => deriv (parallelSlice (fiberField field arg.1.1) arg.1.2.1 arg.1.2.2) arg.2.1
  have vertEq (arg : (Base × Site) × Jet) : vert arg = -Real.sin arg.2.1 • field arg.1 + Real.cos arg.2.1 • normal arg.1 :=
    (((Real.hasDerivAt_cos arg.2.1).smul_const (field arg.1)).add ((Real.hasDerivAt_sin arg.2.1).smul_const (normal arg.1))).deriv
  have vertS : ContDiffAt ℝ 4 vert origin := by
    simp_rw [funext vertEq]
    exact ((by fun_prop : ContDiffAt ℝ 4 (fun arg : (Base × Site) × Jet => -Real.sin arg.2.1) origin).smul
      ((smooth.of_le (by decide)).comp origin contDiffAt_fst)).add ((by fun_prop : ContDiffAt ℝ 4 (fun arg : (Base × Site) × Jet => Real.cos arg.2.1) origin).smul
        ((normalSmooth.of_le (show (4 : WithTop ℕ∞) ≤ 5 by decide)).comp (f := Prod.fst) origin contDiffAt_fst))
  have rateS : ContDiffAt ℝ 4 (fun arg : (Base × Site) × Jet => timeRate param arg.1.2.1) origin := by unfold timeRate; fun_prop (disch := positivity)
  have velS := rateS.smul (timeS.add ((by fun_prop : ContDiffAt ℝ 4 (fun arg : (Base × Site) × Jet => arg.2.2.1) origin).smul vertS))
  have tanS := angleS.add ((by fun_prop : ContDiffAt ℝ 4 (fun arg : (Base × Site) × Jet => arg.2.2.2) origin).smul vertS)
  have area := (((contDiffAt_const (c := (1:ℝ))).add (velS.norm_sq ℝ)).mul (tanS.norm_sq ℝ)).sub ((velS.inner ℝ tanS).pow 2)
  have gram (velocity tangent : Vec 3) (hn : tangent ≠ 0) : 0 < (1+‖velocity‖^2)*‖tangent‖^2 - ⟪velocity,tangent⟫_ℝ^2 := by
    have bound := real_inner_mul_inner_self_le velocity tangent
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at bound
    nlinarith only [bound,sq_pos_of_pos (norm_pos_iff.mpr hn)]
  have density := area.sqrt (gram _ _ nonzero).ne'
  have weight := ((weight_regular hp pos.2.1).of_le (show (4 : WithTop ℕ∞) ≤ ∞ by decide)).comp origin
    (f := fun arg : (Base × Site) × Jet => arg.1.2.1) (by fun_prop)
  have point := (surf.of_le (show (4 : WithTop ℕ∞) ≤ 5 by decide)).comp (f := pull) origin ps
  unfold lag contactDensity
  simp only [Fin.prod_univ_three]
  exact (weight.mul density).mul (((gap_regular point 0).mul (gap_regular point 1)).mul (gap_regular point 2))

theorem raw_regular {field : Base × Site → Vec 3} {param : ℝ} (hp : 0 < param) {pos : Point Base}
    {shape : ℝ → ℝ} (shapeSmooth : ContDiff ℝ ∞ shape) (smooth : ContDiffAt ℝ 6 field (pos.1.1,pos.2))
    (cross : regularCross field (pos.1.1,pos.2)) (nonzero : column field (pos.1.1,pos.2) (pos.1.2 * shape pos.2.1) 0 ≠ 0) :
    ContDiffAt ℝ 2 (raw field param shape) pos := by
  let height := fun arg : Point Base => arg.1.2 * shape arg.2.1
  let radial := fun arg : Point Base => arg.1.2 * deriv shape arg.2.1
  let geo := fun arg : Point Base => (arg.1.1,arg.2)
  have s4 : ContDiff ℝ 4 shape := shapeSmooth.of_le (by decide)
  have d4 : ContDiff ℝ 4 (deriv shape) := (contDiff_infty_iff_deriv.mp shapeSmooth).2.of_le (by decide)
  have hs : ContDiff ℝ 4 height := by dsimp [height]; fun_prop
  have rs : ContDiff ℝ 4 radial := by dsimp [radial]; fun_prop
  have gs : ContDiff ℝ 4 geo := by dsimp [geo]; fun_prop
  have lagS := lag_regular (pos := geo pos) (jet := (height pos,radial pos,0)) hp smooth cross nonzero
  have derivative {fn : Point Base → ℝ → ℝ} {sample : Point Base → ℝ}
      (joint : ContDiffAt ℝ 4 (Function.uncurry fn) (pos,sample pos)) (sampleS : ContDiffAt ℝ 3 sample pos) :
      ContDiffAt ℝ 3 (fun arg => deriv (fn arg) (sample arg)) pos :=
    (joint.fderiv_succ sampleS).clm_apply (contDiffAt_const (c := (1:ℝ)))
  let density := fun arg : Point Base => contactDensity (fiberField field arg.1.1) param arg.2.1 arg.2.2
  have firstS : ContDiffAt ℝ 3 (fun arg : Point Base => deriv (fun vel => density arg (height arg) vel 0) (radial arg)) pos := by
    apply derivative _ ((rs.of_le (by decide)).contDiffAt)
    exact lagS.comp (f := fun arg : Point Base × ℝ => (geo arg.1,height arg.1,arg.2,(0:ℝ))) (pos,radial pos) (by fun_prop)
  have secondS : ContDiffAt ℝ 3 (fun arg : Point Base => deriv (density arg (height arg) (radial arg)) 0) pos := by
    apply derivative (sample := fun _ => 0) _ contDiffAt_const
    exact lagS.comp (f := fun arg : Point Base × ℝ => (geo arg.1,height arg.1,radial arg.1,arg.2)) (pos,(0:ℝ)) (by fun_prop)
  have directS : ContDiffAt ℝ 3 (fun arg : Point Base => deriv (fun val => density arg val (radial arg) 0) (height arg)) pos := by
    apply derivative _ ((hs.of_le (by decide)).contDiffAt)
    exact lagS.comp (f := fun arg : Point Base × ℝ => (geo arg.1,arg.2,radial arg.1,(0:ℝ))) (pos,height pos) (by fun_prop)
  have jet := ((axis_joint (order := 2) 0 firstS).add (axis_joint (order := 2) 1 secondS)).sub (directS.of_le (by decide))
  change ContDiffAt ℝ 2 (fun arg : Point Base => raw field param shape arg) pos
  simp only [raw,numerator,direct] 
  have mom (axis : Fin 2) (base : Base × ℝ) : momentum axis (fiberField field base.1) param (radialTrial shape base.2) =
      fun time label => if axis = 0 then deriv (fun vel => density (base,time,label) (height (base,time,label)) vel 0) (radial (base,time,label))
      else deriv (density (base,time,label) (height (base,time,label)) (radial (base,time,label))) 0 := by
    funext time label; simp only [momentum,radial_partial,angular_partial]; rfl
  simp only [mom,radial_partial,angular_partial,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false]
  exact jet

end Cartan.FoldedEulerNumeratorRegularity

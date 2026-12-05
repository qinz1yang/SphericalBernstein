import Cartan.Lib.SchauderPatchRayCoordinates
import Cartan.Lib.TransverseSlopeGramHessian

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.SchauderPhysicalFluxDerivatives

open DivergenceJets PhysicalSchauderAtlas TransverseSlopeGramHessian

variable {dim amb : ℕ} (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb)

def frameAt (jet : Jet dim) : Frame dim amb :=
  (fderiv ℝ (fun point => Round.normalPoint (chart point) (normal (chart point)) jet.2.1) jet.1,
    Round.normalDirection (chart jet.1) (normal (chart jet.1)) jet.2.1)

set_option maxHeartbeats 1000000 in
private theorem frame_regular {jet : Jet dim} (chartReg : ContDiffAt ℝ 3 chart jet.1)
    (fieldReg : ContDiffAt ℝ 3 (normal ∘ chart) jet.1) : ContDiffAt ℝ 2 (frameAt chart normal) jet := by
  have spaceReg : ContDiffAt ℝ 3 (fun arg : Jet dim × Vec dim => Round.normalPoint (chart arg.2)
      (normal (chart arg.2)) arg.1.2.1) (jet,jet.1) := by
    have heightReg : ContDiffAt ℝ 3 (fun arg : Jet dim × Vec dim => arg.1.2.1) (jet,jet.1) := by fun_prop
    exact (heightReg.cos.smul (chartReg.comp (f := Prod.snd) (jet,jet.1) contDiffAt_snd)).add
      (heightReg.sin.smul (fieldReg.comp (f := Prod.snd) (jet,jet.1) contDiffAt_snd))
  have horReg : ContDiffAt ℝ 2 (fun arg : Jet dim => fderiv ℝ (fun point =>
      Round.normalPoint (chart point) (normal (chart point)) arg.2.1) arg.1) jet :=
    spaceReg.fderiv (f := fun (arg : Jet dim) (point : Vec dim) => Round.normalPoint (chart point) (normal (chart point)) arg.2.1)
      (g := Prod.fst) (m := 2) contDiffAt_fst (by decide)
  have angleReg : ContDiffAt ℝ 2 (fun arg : Jet dim => arg.2.1) jet := by fun_prop
  exact horReg.prodMk ((angleReg.sin.neg.smul ((chartReg.of_le (by decide : (2 : ℕ∞ω) ≤ 3)).comp jet contDiffAt_fst)).add
    (angleReg.cos.smul ((fieldReg.of_le (by decide : (2 : ℕ∞ω) ≤ 3)).comp jet contDiffAt_fst)))

private theorem frame_rank {jet : Jet dim} (chartReg : ContDiffAt ℝ 3 chart jet.1)
    (fieldReg : ContDiffAt ℝ 3 (normal ∘ chart) jet.1)
    (rank : Function.Injective (fderiv ℝ (fun pair : Vec dim × ℝ =>
      Round.normalPoint (chart pair.1) (normal (chart pair.1)) pair.2) (jet.1, jet.2.1))) :
    independent (frameAt chart normal jet) := by
  let pos := jet.1
  let angle := jet.2.1
  let ray := fun pair : Vec dim × ℝ => Round.normalPoint (chart pair.1) (normal (chart pair.1)) pair.2
  have smooth : ContDiffAt ℝ 3 ray (pos,angle) :=
    (contDiffAt_snd.cos.smul (chartReg.comp (f := Prod.fst) (pos,angle) contDiffAt_fst)).add
      (contDiffAt_snd.sin.smul (fieldReg.comp (f := Prod.fst) (pos,angle) contDiffAt_fst))
  let linear := fderiv ℝ ray (pos,angle)
  have derivative := (smooth.differentiableAt (by decide)).hasFDerivAt
  have lineBase := derivative.comp pos ((hasFDerivAt_id pos).prodMk (hasFDerivAt_const angle pos (𝕜 := ℝ)))
  have lineTime := derivative.comp angle ((hasFDerivAt_const pos angle (𝕜 := ℝ)).prodMk (hasFDerivAt_id angle))
  have vertical : HasDerivAt (fun value => ray (pos,value)) (frameAt chart normal jet).2 angle :=
    ((Real.hasDerivAt_cos angle).smul_const (chart pos)).add ((Real.hasDerivAt_sin angle).smul_const (normal (chart pos)))
  have first (vec : Vec dim) : linear (vec,0) = (frameAt chart normal jet).1 vec :=
    DFunLike.congr_fun lineBase.fderiv.symm vec
  have second (scalar : ℝ) : linear (0,scalar) = scalar • (frameAt chart normal jet).2 :=
    DFunLike.congr_fun (lineTime.unique vertical.hasFDerivAt) scalar
  have expansion (arg : Vec dim × ℝ) : linear arg = (frameAt chart normal jet).1 arg.1 + arg.2 • (frameAt chart normal jet).2 := by
    rw [← first, ← second, ← map_add]; simp
  intro left right eq
  apply rank
  exact (expansion left).trans (eq.trans (expansion right).symm)

private def slopeField (pair : Frame dim amb × Vec dim) := gradient (TransverseSlopeGramHessian.area pair.1) pair.2

private theorem slopeField_regular {frame : Frame dim amb} (rank : independent frame) (slope : Vec dim) :
    ContDiffAt ℝ 2 (@slopeField dim amb) (frame,slope) := by
  let gather := fun arg : (Frame dim amb × Vec dim) × Vec dim => (arg.1.1,arg.2)
  have gatherReg : ContDiff ℝ 3 gather := by dsimp [gather]; fun_prop
  have total : ContDiffAt ℝ 3 (fun arg : (Frame dim amb × Vec dim) × Vec dim => TransverseSlopeGramHessian.area arg.1.1 arg.2) ((frame,slope),slope) :=
    ((smooth_area rank slope).of_le (by decide : (3 : ℕ∞ω) ≤ ∞)).comp (f := gather) ((frame,slope),slope) gatherReg.contDiffAt
  have derivReg := total.fderiv (f := fun (pair : Frame dim amb × Vec dim) vec => TransverseSlopeGramHessian.area pair.1 vec)
    (g := Prod.snd) (contDiffAt_snd (n := 2)) (by decide)
  exact (toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ derivReg

variable {chart normal}

private def slopeTerm (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb) (jet : Jet dim) :=
  slopeField (frameAt chart normal jet, jet.2.2)

private def heightTerm (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb) (jet : Jet dim) :=
  deriv (fun height => density chart normal (jet.1,height,jet.2.2)) jet.2.1

private theorem terms_regular {jet : Jet dim} (chartReg : ContDiffAt ℝ 3 chart jet.1)
    (fieldReg : ContDiffAt ℝ 3 (normal ∘ chart) jet.1) (rank : independent (frameAt chart normal jet)) :
    ContDiffAt ℝ 2 (slopeTerm chart normal) jet ∧ ContDiffAt ℝ 1 (heightTerm chart normal) jet := by
  have gather : ContDiffAt ℝ 2 (fun arg : Jet dim => (frameAt chart normal arg, arg.2.2)) jet :=
    (frame_regular chart normal chartReg fieldReg).prodMk (contDiffAt_snd.comp jet contDiffAt_snd)
  have den := ((smooth_area rank jet.2.2).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).comp jet gather
  have densityReg : ContDiffAt ℝ 2 (density chart normal) jet := den
  have reshuffle : ContDiff ℝ 2 (fun pair : Jet dim × ℝ => (pair.1.1,pair.2,pair.1.2.2)) := by fun_prop
  have heightReg := densityReg.comp (jet,jet.2.1) reshuffle.contDiffAt
  have evaluation : ContDiffAt ℝ 1 (fun arg : Jet dim => arg.2.1) jet := by fun_prop
  have partialReg := heightReg.fderiv (f := fun (arg : Jet dim) height => density chart normal (arg.1,height,arg.2.2))
    evaluation (by decide)
  exact ⟨(slopeField_regular rank _).comp jet gather, partialReg.clm_apply (contDiffAt_const (c := (1:ℝ)))⟩

private theorem slope_pairing {jet : Jet dim} (time : ℝ) (rank : independent (frameAt chart normal jet))
    (left right : Vec dim) : ⟪slopeDerivative (flux chart normal time) jet left, right⟫_ℝ =
      fderiv ℝ (fderiv ℝ (TransverseSlopeGramHessian.area (frameAt chart normal jet))) jet.2.2 left right := by
  let func := TransverseSlopeGramHessian.area (frameAt chart normal jet)
  have reg : ContDiffAt ℝ 2 func jet.2.2 :=
    ((smooth_area rank jet.2.2).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).comp jet.2.2 (contDiffAt_const.prodMk contDiffAt_id)
  let dualInv := (toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have grad := dualInv.hasFDerivAt.comp jet.2.2 ((reg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  change ⟪fderiv ℝ (fun vec => gradient func vec - (1-time) • slopeTerm chart normal (jet.1,0,0)) jet.2.2 left,right⟫_ℝ = _
  rw [fderiv_sub_const, show fderiv ℝ (gradient func) jet.2.2 = _ from grad.fderiv]
  change ((toDual ℝ (Vec dim)) ((toDual ℝ (Vec dim)).symm (fderiv ℝ (fderiv ℝ func) jet.2.2 left))) right = _
  rw [LinearIsometryEquiv.apply_symm_apply]

open PhysicalDistanceSchauder PhysicalSignedTube SchauderPatchRayCoordinates

theorem patch_data {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (tube : SignedTube dim center normal) (patch : Patch (dim+4) (dim+6) (centerSet dim center))
    {jet : Jet (dim+4)} (inside : jet.1 ∈ ball (dim+4) 3) (strip : |jet.2.1| ≤ 1 / 1024) (time : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (flux patch.chart normal)) (time,jet) ∧
    ContDiffAt ℝ 1 (Function.uncurry (source patch.chart normal)) (time,jet) ∧
    (∀ left right, ⟪slopeDerivative (flux patch.chart normal time) jet left,right⟫_ℝ =
      ⟪left,slopeDerivative (flux patch.chart normal time) jet right⟫_ℝ) ∧
    ∀ vec ≠ 0, 0 < ⟪slopeDerivative (flux patch.chart normal time) jet vec,vec⟫_ℝ := by
  let zeroJet := fun arg : Jet (dim+4) => (arg.1,(0:ℝ),(0:Vec (dim+4)))
  have zeroReg : ContDiff ℝ 2 zeroJet := by dsimp [zeroJet]; fun_prop
  have chartReg := (patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds inside)).of_le (show 3 ≤ (4 : ℕ∞ω) by decide)
  obtain ⟨fieldReg, rank⟩ := patch_ray tube patch inside
  have frameRank := frame_rank patch.chart normal (jet := jet) chartReg fieldReg (rank _ strip)
  have zeroRank := frame_rank patch.chart normal (jet := zeroJet jet) chartReg fieldReg (rank 0 (by norm_num))
  obtain ⟨slopeReg, heightReg⟩ := terms_regular chartReg fieldReg frameRank
  obtain ⟨zeroSlopeReg, zeroHeightReg⟩ := terms_regular (jet := zeroJet jet) chartReg fieldReg zeroRank
  have scalarReg : ContDiffAt ℝ 2 (fun pair : ℝ × Jet (dim+4) => 1 - pair.1) (time,jet) := by fun_prop
  have zeroPairReg := zeroReg.contDiffAt.comp (time,jet) contDiffAt_snd
  have fluxSmooth := (slopeReg.comp (f := Prod.snd) (time,jet) contDiffAt_snd).sub
    (scalarReg.smul (zeroSlopeReg.comp (f := zeroJet ∘ Prod.snd) (time,jet) zeroPairReg))
  have sourceSmooth := (heightReg.comp (f := Prod.snd) (time,jet) contDiffAt_snd).sub
    ((scalarReg.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).mul
      (zeroHeightReg.comp (f := zeroJet ∘ Prod.snd) (time,jet) (zeroPairReg.of_le (by decide : (1 : ℕ∞ω) ≤ 2))))
  refine ⟨fluxSmooth, sourceSmooth, ?_, ?_⟩
  · intro left right
    rw [real_inner_comm (slopeDerivative (flux patch.chart normal time) jet right) left,
      slope_pairing time frameRank, slope_pairing time frameRank]
    have regular : ContDiffAt ℝ 2 (TransverseSlopeGramHessian.area (frameAt patch.chart normal jet)) jet.2.2 :=
      ((smooth_area frameRank _).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).comp jet.2.2 (contDiffAt_const.prodMk contDiffAt_id)
    exact (regular.isSymmSndFDerivAt (by simp)).eq left right
  · intro vec nonzero
    rw [slope_pairing time frameRank]
    apply hessian_pos frameRank _ jet.2.2 nonzero
    obtain ⟨normNormal, orthog⟩ := tube.unit _ (chart_mem patch inside)
    obtain ⟨spherePoint, _, eq⟩ := chart_mem patch inside
    have normBase : ‖patch.chart jet.1‖ = 1 := eq ▸ mem_sphere_zero_iff_norm.mp spherePoint.property
    let foot := patch.chart jet.1
    have rev : ⟪normal foot,foot⟫_ℝ = 0 := (real_inner_comm ..).trans orthog
    change ⟪Round.normalDirection foot (normal foot) jet.2.1, Round.normalDirection foot (normal foot) jet.2.1⟫_ℝ = 1
    have hh : ⟪foot,foot⟫_ℝ = 1 := by simp only [real_inner_self_eq_norm_sq, foot, normBase, one_pow]
    have nn : ⟪normal foot,normal foot⟫_ℝ = 1 := by simp only [real_inner_self_eq_norm_sq, foot, normNormal, one_pow]
    simp only [Round.normalDirection, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hh, nn, orthog, rev, foot]
    nlinarith [Real.sin_sq_add_cos_sq jet.2.1]

end Cartan.SchauderPhysicalFluxDerivatives

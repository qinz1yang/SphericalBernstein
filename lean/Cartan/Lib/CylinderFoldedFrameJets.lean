import Cartan.Lib.CylinderFoldedScalarJets
import Cartan.Lib.CylinderInteriorRadialInverse
import Cartan.Lib.CylinderOpenSliceJets

noncomputable section

open Set
open scoped ContDiff
open Cartan.CylinderFoldedScalarJets

namespace Cartan.CylinderFoldedFrameJets

private theorem four_regular {pos : ℝ × ℝ} {first second third fourth : ℝ × ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 first pos) (hs : ContDiffAt ℝ 2 second pos)
    (ht : ContDiffAt ℝ 2 third pos) (hl : ContDiffAt ℝ 2 fourth pos) :
    ContDiffAt ℝ 2 (fun q => (!₂[first q, second q, third q, fourth q] : Vec 4)) pos := by
  apply (contDiffAt_piLp 2).mpr
  intro idx
  fin_cases idx
  · exact hf
  · exact hs
  · exact ht
  · exact hl

private theorem rotate_regular {pos : ℝ × ℝ} {angle : ℝ × ℝ → ℝ} {vector : ℝ × ℝ → Vec 4}
    (angleSmooth : ContDiffAt ℝ 2 angle pos) (vecSmooth : ContDiffAt ℝ 2 vector pos) :
    ContDiffAt ℝ 2 (fun q => rotateSection (angle q) (vector q)) pos := by
  have coords := (contDiffAt_piLp 2).mp vecSmooth
  exact four_regular ((angleSmooth.cos.mul (coords 0)).sub (angleSmooth.sin.mul (coords 1)))
    ((angleSmooth.sin.mul (coords 0)).add (angleSmooth.cos.mul (coords 1))) (coords 2) (coords 3)

theorem frame_regular (data : MovingData) {param : ℝ} (chart : closedChart data) (geo : geoParams param)
    {pos : ℝ × ℝ} (hr : Real.sin pos.1 ^ 2 ∈ Ioo 0 1) (hz : pos.2 ∈ Ioo 0 (Real.pi/6)) :
    ContDiffAt ℝ 2 (Function.uncurry (foldedFrame firstScale secondScale data.base)) pos := by
  let radius := fun q : ℝ × ℝ => Real.sin q.1
  let axial := fun q : ℝ × ℝ => Real.cos q.1
  let radial := fun q => radius q ^ 2
  let sine := fun q : ℝ × ℝ => Real.sin (3*q.2)
  let cosine := fun q : ℝ × ℝ => Real.cos (3*q.2)
  let args := fun q => (radial q, sine q ^ 2)
  let height := heightAt data.base ∘ args
  let turn := turnAt data.base ∘ args
  let tangent := tangentAt data.base ∘ args
  let slope := slopeAt data.base ∘ args
  let angle := fun q : ℝ × ℝ => q.2 + Real.arctan (sine q * cosine q * turn q)
  let meridian := fun q => -radial q * height q * tangent q + (1 - radial q) * slope q
  let axialNorm := fun q => -height q * tangent q - slope q
  let ray := fun q => (!₂[radius q, 0, axial q, radius q ^ 3 * sine q * height q] : Vec 4)
  let normal := fun q => (!₂[radial q * sine q * meridian q, -3 * radial q * cosine q * height q,
    axial q * radius q ^ 3 * sine q * axialNorm q, tangent q] : Vec 4)
  have rSmooth : ContDiffAt ℝ 2 radius pos := contDiffAt_fst.sin
  have aSmooth : ContDiffAt ℝ 2 axial pos := contDiffAt_fst.cos
  have radialSmooth : ContDiffAt ℝ 2 radial pos := rSmooth.pow 2
  have sinSmooth : ContDiffAt ℝ 2 sine pos := (contDiffAt_const.mul contDiffAt_snd).sin
  have cosSmooth : ContDiffAt ℝ 2 cosine pos := (contDiffAt_const.mul contDiffAt_snd).cos
  have argSmooth : ContDiffAt ℝ 2 args pos := radialSmooth.prodMk (sinSmooth.pow 2)
  have base := base_regular data.base (pos := args pos) hr ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have heightSmooth : ContDiffAt ℝ 2 height pos := base.height.comp pos argSmooth
  have turnSmooth : ContDiffAt ℝ 2 turn pos := base.turn.comp pos argSmooth
  have tanSmooth : ContDiffAt ℝ 2 tangent pos := base.tangent.comp pos argSmooth
  have slopeSmooth : ContDiffAt ℝ 2 slope pos := base.slope.comp pos argSmooth
  have angleSmooth : ContDiffAt ℝ 2 angle pos := contDiffAt_snd.add
    (Real.contDiff_arctan.contDiffAt.comp pos ((sinSmooth.mul cosSmooth).mul turnSmooth))
  have meridianSmooth : ContDiffAt ℝ 2 meridian pos :=
    (((radialSmooth.neg.mul heightSmooth).mul tanSmooth).add ((contDiffAt_const.sub radialSmooth).mul slopeSmooth))
  have axialNormSmooth : ContDiffAt ℝ 2 axialNorm pos := (heightSmooth.neg.mul tanSmooth).sub slopeSmooth
  have raySmooth : ContDiffAt ℝ 2 ray pos := four_regular rSmooth contDiffAt_const aSmooth
    (((rSmooth.pow 3).mul sinSmooth).mul heightSmooth)
  have normalSmooth : ContDiffAt ℝ 2 normal pos := four_regular ((radialSmooth.mul sinSmooth).mul meridianSmooth)
    (((contDiffAt_const.mul radialSmooth).mul cosSmooth).mul heightSmooth)
    (((aSmooth.mul (rSmooth.pow 3)).mul sinSmooth).mul axialNormSmooth) tanSmooth
  have radiusNe : radius pos ≠ 0 := fun zero => by
    have lower : 0 < radius pos ^ 2 := hr.1
    rw [zero] at lower; norm_num at lower
  have axialNe : axial pos ≠ 0 := fun zero => by
    have sum := Real.sin_sq_add_cos_sq pos.1
    change Real.cos pos.1 = 0 at zero
    rw [zero] at sum; linarith [hr.2]
  have sineNe : sine pos ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [hz.1])
    (by linarith [hz.2, Real.pi_pos])).ne'
  have cosNe : cosine pos ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_pos], by linarith [hz.2]⟩).ne'
  have rayNe : ray pos ≠ 0 := fun zero => radiusNe (congrArg (fun v : Vec 4 => v 0) zero)
  have normalNe : normal pos ≠ 0 := by
    intro zero
    have vanT : tangent pos = 0 := congrArg (fun v : Vec 4 => v 3) zero
    have vanH : -3 * radial pos * cosine pos * height pos = 0 := congrArg (fun v : Vec 4 => v 1) zero
    have vanA : axial pos * radius pos ^ 3 * sine pos * axialNorm pos = 0 := congrArg (fun v : Vec 4 => v 2) zero
    have radialNe : radial pos ≠ 0 := hr.1.ne'
    have heightZero := (mul_eq_zero.mp vanH).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) radialNe) cosNe)
    have axisZero := (mul_eq_zero.mp vanA).resolve_left (mul_ne_zero (mul_ne_zero axialNe (pow_ne_zero 3 radiusNe)) sineNe)
    change -height pos * tangent pos - slope pos = 0 at axisZero
    have slopeZero : slope pos = 0 := by simpa [vanT] using axisZero
    have positive := (chart param geo pos.2 (Ioo_subset_Icc_self hz) (radial pos) (Ioo_subset_Icc_self hr)).1
    change 0 < (1 + radial pos ^ 3 * sine pos ^ 2 * height pos ^ 2) * tangent pos ^ 2 +
      radial pos ^ 2 * ((1 - radial pos) * sine pos ^ 2 * slope pos ^ 2 + 9 * (1-sine pos ^ 2) * height pos ^ 2) at positive
    simp [vanT, heightZero, slopeZero] at positive
  exact (rotate_regular angleSmooth (CylinderOpenSliceJets.direction_regular raySmooth rayNe)).prodMk
    (rotate_regular angleSmooth (CylinderOpenSliceJets.direction_regular normalSmooth normalNe))

theorem compactPoint_regular (data : MovingData) {param : ℝ} (chart : closedChart data) (geo : geoParams param)
    {pos : ℝ × ℝ} (hr : Real.sin pos.1 ^ 2 ∈ Ioo 0 1) (hz : pos.2 ∈ Ioo 0 (Real.pi/6)) :
    ContDiffAt ℝ 2 (Function.uncurry (compactPoint data param)) pos := by
  let args := fun q : ℝ × ℝ => (Real.sin q.1 ^ 2, Real.sin (3*q.2))
  have argSmooth : ContDiffAt ℝ 2 args pos := by unfold args; fun_prop
  have angle := (angle_regular data param (pos := args pos) hr).comp pos argSmooth
  have frame := frame_regular data chart geo hr hz
  have first := (contDiffAt_piLp 2).mp (contDiffAt_fst.comp pos frame)
  have second := (contDiffAt_piLp 2).mp (contDiffAt_snd.comp pos frame)
  have complexCos : ContDiff ℝ 2 Complex.cos := Complex.contDiff_cos.restrict_scalars ℝ
  have complexSin : ContDiff ℝ 2 Complex.sin := Complex.contDiff_sin.restrict_scalars ℝ
  have coeSmooth : ContDiff ℝ 2 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  apply (contDiffAt_piLp 2).mpr
  intro idx
  exact Complex.reCLM.contDiff.contDiffAt.comp pos
    (((coeSmooth.contDiffAt.comp pos (first idx)).mul (complexCos.contDiffAt.comp pos angle)).add
     ((coeSmooth.contDiffAt.comp pos (second idx)).mul (complexSin.contDiffAt.comp pos angle)))

theorem angularSlice_regular (data : MovingData) {param : ℝ} (chart : closedChart data) (geo : geoParams param)
    (inverse : inverseBranch data param) (branch : branchNorm data param) {pos : ℝ × ℝ}
    (hz : pos.2 ∈ Ioo 0 (Real.pi/6)) : ContDiffAt ℝ 2 (Function.uncurry (angularSlice data param)) pos := by
  obtain ⟨betaSmooth, radial⟩ := CylinderInteriorRadialInverse.sourceBeta_regular inverse hz
    (fun r hr => target_regular data chart geo (pos := (r,pos.2)) hr hz)
  let source := fun q : ℝ × ℝ => (sourceBeta data param q.1 q.2, q.2)
  have sourceSmooth : ContDiffAt ℝ 2 source pos := betaSmooth.prodMk contDiffAt_snd
  let compact := Function.uncurry (compactPoint data param) ∘ source
  have regular : ContDiffAt ℝ 2 compact pos :=
    (compactPoint_regular data chart geo (pos := source pos) radial hz).comp pos sourceSmooth
  let angular := fun q => (!₂[compact q 0, compact q 1, compact q 3] : Vec 3)
  have raw : ContDiffAt ℝ 2 angular pos := by
    apply (contDiffAt_piLp 2).mpr
    intro idx; fin_cases idx
    · exact (contDiffAt_piLp 2).mp regular 0
    · exact (contDiffAt_piLp 2).mp regular 1
    · exact (contDiffAt_piLp 2).mp regular 3
  apply CylinderOpenSliceJets.direction_regular raw
  intro vanish
  apply (CylinderOpenSliceJets.branch_nondegenerate branch hz).2.1
  change direction (angular pos) = 0
  simp [vanish, direction]

end Cartan.CylinderFoldedFrameJets

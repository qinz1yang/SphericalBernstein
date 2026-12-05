import Cartan.Spec.folded_round_section_offbinding_unit_c1
import Cartan.Lib.FoldedMeridianFrameRegularity
import Cartan.Lib.FoldedMeridianUndilation

open Set
open scoped ContDiff

namespace Cartan.Proof

open Folded FoldedSlice

private theorem smooth_row_angle (data : MovingData) (rows : BandRows)
    (smoothRows : ∀ band, ContDiff ℝ Round.smoothOrder (rows band))
    {site : ℝ × ℝ} (positive : 0 < Real.sin site.1 ^ 2) :
    ContDiffAt ℝ ∞ (fun point : ℝ × ℝ =>
      let radial := Real.sin point.1 ^ 2
      let sine := Real.sin (3 * point.2)
      let value := native splineScale radial
      seedAngle firstScale secondScale data.seed radial sine + (√value) ^ 3 *
        ∑ band : Fin 96, legendre (2 * band.val + 1) sine * rows band value) site := by
  let radial (point : ℝ × ℝ) := Real.sin point.1 ^ 2
  let sine (point : ℝ × ℝ) := Real.sin (3 * point.2)
  have radSmooth : ContDiffAt ℝ ∞ radial site := contDiffAt_fst.sin.pow 2
  have sinSmooth : ContDiffAt ℝ ∞ sine site := (contDiffAt_const.mul contDiffAt_snd).sin
  have mem : radial site ∈ Icc (0 : ℝ) 1 := ⟨positive.le, Real.sin_sq_le_one _⟩
  have firstPos : 0 < firstScale := by norm_num [firstScale]
  have secondPos : 0 < secondScale := by norm_num [secondScale]
  have splinePos : 0 < splineScale := by norm_num [splineScale]
  have secondNe : native secondScale (radial site) ≠ 0 :=
    (div_pos positive (FittedSquareModel.stretch_positive secondPos mem)).ne'
  have splineNe : native splineScale (radial site) ≠ 0 :=
    (div_pos positive (FittedSquareModel.stretch_positive splinePos mem)).ne'
  have seedSmooth : ContDiffAt ℝ ∞ (fun point => seedAngle firstScale secondScale data.seed
      (radial point) (sine point)) site := by
    unfold seedAngle
    fun_prop (disch := assumption)
  have valueSmooth : ContDiffAt ℝ ∞ (fun point => native splineScale (radial point)) site := by
    fun_prop (disch := assumption)
  exact seedSmooth.add (((valueSmooth.sqrt splineNe).pow 3).mul (ContDiffAt.sum fun band _ =>
    (legendre_regular (2 * band.val + 1) sinSmooth).mul ((smoothRows band).contDiffAt.comp site valueSmooth)))

theorem folded_round_section_offbinding_unit_c1 : Cartan.Spec.folded_round_section_offbinding_unit_c1 := by
  intro data param tube rows smoothRows site inside
  refine ⟨FoldedMeridianUndilation.roundSection_unit data rows tube inside.2, ?_⟩
  have betaMem : site.1 ∈ Ioc (0 : ℝ) (Real.pi / 2) := inside.1
  have sinPos := Real.sin_pos_of_pos_of_lt_pi betaMem.1 (by linarith [betaMem.2, Real.pi_pos])
  have radialMem : Real.sin site.1 ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have normalPos := (FittedSquareLevels.radial_facts tube site.2 radialMem).1
  rw [← baseNormal_norm_sq] at normalPos
  have normalNe : baseNormal data.base site.1 site.2 ≠ 0 := by
    intro zero
    simp [zero] at normalPos
  have frameSmooth := FoldedMeridianFrameRegularity.smooth_frame data.base site normalNe
  have angleSmooth := smooth_row_angle data rows smoothRows (site := site) (pow_pos sinPos 2)
  exact ((angleSmooth.cos.smul (contDiffAt_fst.comp site frameSmooth)).add
    (angleSmooth.sin.smul (contDiffAt_snd.comp site frameSmooth))).of_le (by simp)

end Cartan.Proof

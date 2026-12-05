import Cartan.Lib.FittedSquareDifferentials
import Cartan.Lib.MovingFoldedFrameSmooth
import Cartan.Lib.CylinderOpenSliceJets

open Set
open scoped ContDiff

namespace Cartan.FoldedMeridianFrameRegularity

open FoldedSlice MovingFoldedFrameSmooth

theorem smooth_frame (base : FoldedBase) (site : ℝ × ℝ)
    (nonzero : baseNormal base site.1 site.2 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (foldedFrame firstScale secondScale base)) site := by
  let radius (point : ℝ × ℝ) := Real.sin point.1
  let axial (point : ℝ × ℝ) := Real.cos point.1
  let radial (point : ℝ × ℝ) := radius point ^ 2
  let sine (point : ℝ × ℝ) := Real.sin (3 * point.2)
  let cosine (point : ℝ × ℝ) := Real.cos (3 * point.2)
  let square (point : ℝ × ℝ) := sine point ^ 2
  have radiusSmooth : ContDiffAt ℝ ∞ radius site := contDiffAt_fst.sin
  have axialSmooth : ContDiffAt ℝ ∞ axial site := contDiffAt_fst.cos
  have radialSmooth : ContDiffAt ℝ ∞ radial site := radiusSmooth.pow 2
  have sineSmooth : ContDiffAt ℝ ∞ sine site := (contDiffAt_const.mul contDiffAt_snd).sin
  have cosineSmooth : ContDiffAt ℝ ∞ cosine site := (contDiffAt_const.mul contDiffAt_snd).cos
  have squareSmooth : ContDiffAt ℝ ∞ square site := sineSmooth.pow 2
  have radialMem : radial site ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have squareMem : square site ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have heightSmooth : ContDiffAt ℝ ∞ (fun point => heightAt base (radial point)) site := by
    fun_prop (disch := assumption)
  have turnSmooth : ContDiffAt ℝ ∞ (fun point => turning base (radial point) (square point)) site := by
    fun_prop (disch := assumption)
  have rotationSmooth : ContDiffAt ℝ ∞ (fun point : ℝ × ℝ => rotAngle base point.1 point.2) site :=
    contDiffAt_snd.add (((sineSmooth.mul cosineSmooth).mul turnSmooth).arctan)
  have heightDeriv : ContDiffAt ℝ ∞ (fun point => deriv (heightAt base) (radial point)) site := by
    apply partial_smooth (family := fun _ : ℝ × ℝ => heightAt base) (input := radialSmooth)
    change ContDiffAt ℝ ∞ (fun point : (ℝ × ℝ) × ℝ => heightAt base point.2) _
    fun_prop (disch := assumption)
  have angularDeriv : ContDiffAt ℝ ∞
      (fun point => deriv (turning base (radial point)) (square point)) site := by
    apply partial_smooth (family := fun point value => turning base (radial point) value) (input := squareSmooth)
    change ContDiffAt ℝ ∞ (fun point : (ℝ × ℝ) × ℝ => turning base (radial point.1) point.2) _
    fun_prop (disch := assumption)
  have radialDeriv : ContDiffAt ℝ ∞
      (fun point => deriv (fun value => turning base value (square point)) (radial point)) site := by
    apply partial_smooth (family := fun point value => turning base value (square point)) (input := radialSmooth)
    change ContDiffAt ℝ ∞ (fun point : (ℝ × ℝ) × ℝ => turning base point.2 (square point.1)) _
    fun_prop (disch := assumption)
  have gainSmooth : ContDiffAt ℝ ∞ (fun point => gain base (radial point) (square point)) site := by
    have nonneg := mul_nonneg (mul_nonneg squareMem.1 (sub_nonneg.mpr squareMem.2))
      (sq_nonneg (turning base (radial site) (square site)))
    unfold gain
    apply ContDiffAt.inv
    · fun_prop (disch := assumption)
    · linarith
  have tangentSmooth : ContDiffAt ℝ ∞ (fun point => tangentAt base (radial point) (square point)) site := by
    unfold tangentAt
    fun_prop (disch := assumption)
  have slopeSmooth : ContDiffAt ℝ ∞ (fun point => slopeAt base (radial point) (square point)) site := by
    unfold slopeAt
    fun_prop (disch := assumption)
  have raySmooth : ContDiffAt ℝ ∞ (fun point : ℝ × ℝ => baseRay base point.1 point.2) site := by
    change ContDiffAt ℝ ∞ (fun point => rayVec (radius point) (axial point) (sine point)
      (heightAt base (radial point))) site
    unfold rayVec
    apply vec4 <;> fun_prop (disch := assumption)
  have normalSmooth : ContDiffAt ℝ ∞ (fun point : ℝ × ℝ => baseNormal base point.1 point.2) site := by
    change ContDiffAt ℝ ∞ (fun point => normalVec (radius point) (axial point) (sine point) (cosine point)
      (heightAt base (radial point)) (tangentAt base (radial point) (square point))
      (slopeAt base (radial point) (square point))) site
    unfold normalVec
    apply vec4 <;> fun_prop (disch := assumption)
  exact (rotate_smooth rotationSmooth (CylinderOpenSliceJets.direction_regular raySmooth
    (baseRay_ne_zero base site.1 site.2))).prodMk
    (rotate_smooth rotationSmooth (CylinderOpenSliceJets.direction_regular normalSmooth nonzero))

end Cartan.FoldedMeridianFrameRegularity

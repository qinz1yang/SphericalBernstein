import Cartan.Lib.MovingFoldedFrameSmooth
import Cartan.Lib.FoldedOrbitGapForms

noncomputable section

open Function
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedContactDensitySmoothEval

private def parallelMap (points : Field (Vec 3)) (input : (ℝ × ℝ) × ℝ) : Vec 3 :=
  parallelSlice points input.1.1 input.1.2 input.2

private theorem parallel_smooth {points : Field (Vec 3)} {site : ℝ × ℝ} (angle : ℝ)
    (position : ContDiffAt ℝ ∞ (uncurry points) site)
    (normal : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) site) :
    ContDiffAt ℝ ∞ (parallelMap points) (site, angle) := by
  have left := position.comp (f := Prod.fst) (site, angle) contDiffAt_fst
  have right := normal.comp (f := Prod.fst) (site, angle) contDiffAt_fst
  exact (contDiffAt_snd.cos.smul left).add (contDiffAt_snd.sin.smul right)

def angularColumn (points : Field (Vec 3)) (site : ℝ × ℝ) (angle slope : ℝ) : Vec 3 :=
  deriv (fun label => parallelSlice points site.1 label angle) site.2 +
    slope • deriv (parallelSlice points site.1 site.2) angle

theorem angularColumn_eq_deriv {points : Field (Vec 3)} {site : ℝ × ℝ} {height : ℝ → ℝ}
    (position : ContDiffAt ℝ ∞ (uncurry points) site)
    (normal : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) site)
    (heightDiff : DifferentiableAt ℝ height site.2) :
    angularColumn points site (height site.2) (deriv height site.2) =
      deriv (fun label => parallelSlice points site.1 label (height label)) site.2 := by
  let surface := fun pair : ℝ × ℝ => parallelSlice points site.1 pair.1 pair.2
  let base := (site.2, height site.2)
  have smooth : ContDiffAt ℝ ∞ surface base :=
    (parallel_smooth (height site.2) position normal).comp (f := fun pair : ℝ × ℝ =>
      ((site.1, pair.1), pair.2)) base ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
  let linear := fderiv ℝ surface base
  have along := (smooth.differentiableAt (by simp)).hasFDerivAt
  have fixed : deriv (fun label => parallelSlice points site.1 label (height site.2)) site.2 = linear (1, 0) :=
    (along.comp_hasDerivAt (l := surface) (f := fun label => (label, height site.2)) site.2
      ((hasDerivAt_id' site.2).prodMk (hasDerivAt_const _ (height site.2)))).deriv
  have vertical : deriv (parallelSlice points site.1 site.2) (height site.2) = linear (0, 1) :=
    (along.comp_hasDerivAt (l := surface) (f := fun angle => (site.2, angle)) (height site.2)
      ((hasDerivAt_const _ site.2).prodMk (hasDerivAt_id' _))).deriv
  have total : deriv (fun label => parallelSlice points site.1 label (height label)) site.2 =
      linear (1, deriv height site.2) :=
    (along.comp_hasDerivAt (l := surface) (f := fun label => (label, height label)) site.2
      ((hasDerivAt_id' site.2).prodMk heightDiff.hasDerivAt)).deriv
  rw [angularColumn, fixed, vertical, total, ← map_smul, ← map_add]
  apply congrArg linear
  ext <;> simp

private theorem gram_pos (velocity tangent : Vec 3) (nonzero : tangent ≠ 0) :
    0 < (1 + ‖velocity‖ ^ 2) * ‖tangent‖ ^ 2 - ⟪velocity, tangent⟫_ℝ ^ 2 := by
  have bound := real_inner_mul_inner_self_le velocity tangent
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at bound
  nlinarith only [bound, sq_pos_of_pos (norm_pos_iff.mpr nonzero)]

theorem smooth {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {points : Field (Vec 3)} {param : ℝ} (positive : 0 < param)
    {siteAt : Space → ℝ × ℝ} {angle radial angular : Space → ℝ} {origin : Space}
    (siteSmooth : ContDiffAt ℝ ∞ siteAt origin) (angleSmooth : ContDiffAt ℝ ∞ angle origin)
    (radialSmooth : ContDiffAt ℝ ∞ radial origin) (angularSmooth : ContDiffAt ℝ ∞ angular origin)
    (position : ContDiffAt ℝ ∞ (uncurry points) (siteAt origin))
    (normal : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) (siteAt origin))
    (nonzero : angularColumn points (siteAt origin) (angle origin) (angular origin) ≠ 0) :
    ContDiffAt ℝ ∞ (fun arg => contactDensity points param (siteAt arg).1 (siteAt arg).2
      (angle arg) (radial arg) (angular arg)) origin := by
  have chart := parallel_smooth (angle origin) position normal
  let surface := fun arg => parallelMap points (siteAt arg, angle arg)
  have surfaceSmooth : ContDiffAt ℝ ∞ surface origin :=
    chart.comp (f := fun arg => (siteAt arg, angle arg)) origin (siteSmooth.prodMk angleSmooth)
  let vertical := fun arg => deriv (parallelSlice points (siteAt arg).1 (siteAt arg).2) (angle arg)
  have verticalSmooth : ContDiffAt ℝ ∞ vertical origin := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg => parallelSlice points (siteAt arg).1 (siteAt arg).2)
      (input := angleSmooth)
    exact chart.comp (f := fun pair : Space × ℝ => (siteAt pair.1, pair.2)) (origin, angle origin)
      ((siteSmooth.comp (f := Prod.fst) (origin, angle origin) contDiffAt_fst).prodMk contDiffAt_snd)
  let timePartial := fun arg => deriv (fun time => parallelSlice points time (siteAt arg).2 (angle arg)) (siteAt arg).1
  have timeSmooth : ContDiffAt ℝ ∞ timePartial origin := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg time => parallelSlice points time (siteAt arg).2 (angle arg))
      (input := siteSmooth.fst)
    let base := (origin, (siteAt origin).1)
    exact chart.comp (f := fun pair : Space × ℝ => ((pair.2, (siteAt pair.1).2), angle pair.1)) base
      ((contDiffAt_snd.prodMk (siteSmooth.snd.comp (f := Prod.fst) base contDiffAt_fst)).prodMk
        (angleSmooth.comp (f := Prod.fst) base contDiffAt_fst))
  let labelPartial := fun arg => deriv (fun label => parallelSlice points (siteAt arg).1 label (angle arg)) (siteAt arg).2
  have labelSmooth : ContDiffAt ℝ ∞ labelPartial origin := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg label => parallelSlice points (siteAt arg).1 label (angle arg))
      (input := siteSmooth.snd)
    let base := (origin, (siteAt origin).2)
    exact chart.comp (f := fun pair : Space × ℝ => (((siteAt pair.1).1, pair.2), angle pair.1)) base
      (((siteSmooth.fst.comp (f := Prod.fst) base contDiffAt_fst).prodMk contDiffAt_snd).prodMk
        (angleSmooth.comp (f := Prod.fst) base contDiffAt_fst))
  have rate : ContDiffAt ℝ ∞ (timeRate param) (siteAt origin).1 := by
    unfold timeRate
    fun_prop (disch := positivity)
  have weight : ContDiffAt ℝ ∞ (timeWeight param) (siteAt origin).1 := by
    unfold timeWeight
    simp only [ite_eq_right positive.ne']
    apply ContDiffAt.mul (by fun_prop)
    apply ContDiffAt.rpow_const_of_ne (by fun_prop)
    dsimp
    positivity
  have ratePos : 0 < timeRate param (siteAt origin).1 := by unfold timeRate; positivity
  let velocity := fun arg => timeRate param (siteAt arg).1 • (timePartial arg + radial arg • vertical arg)
  let tangent := fun arg => labelPartial arg + angular arg • vertical arg
  have velocitySmooth : ContDiffAt ℝ ∞ velocity origin :=
    (rate.comp origin siteSmooth.fst).smul (timeSmooth.add (radialSmooth.smul verticalSmooth))
  have tangentSmooth : ContDiffAt ℝ ∞ tangent origin := labelSmooth.add (angularSmooth.smul verticalSmooth)
  have areaSmooth := (((contDiffAt_const (c := (1 : ℝ))).add (velocitySmooth.norm_sq ℝ)).mul
    (tangentSmooth.norm_sq ℝ)).sub ((velocitySmooth.inner ℝ tangentSmooth).pow 2)
  have rootSmooth := areaSmooth.sqrt (gram_pos (velocity origin) (tangent origin) nonzero).ne'
  have gaps (index : Fin 3) : ContDiffAt ℝ ∞ (fun arg => sliceGap (surface arg) index) origin := by
    have coord := (contDiffAt_piLp 2).mp surfaceSmooth
    fin_cases index
    · exact coord 0
    · exact (coord 0).add (contDiffAt_const.mul (coord 1))
    · exact (coord 0).sub (contDiffAt_const.mul (coord 1))
  change ContDiffAt ℝ ∞ (fun arg => timeWeight param (siteAt arg).1 / timeRate param (siteAt arg).1 *
    √((1 + ‖velocity arg‖ ^ 2) * ‖tangent arg‖ ^ 2 - ⟪velocity arg, tangent arg⟫_ℝ ^ 2) *
    ∏ index : Fin 3, sliceGap (surface arg) index) origin
  simp only [Fin.prod_univ_three]
  exact (((weight.div rate ratePos.ne').comp origin siteSmooth.fst).mul rootSmooth).mul
    (((gaps 0).mul (gaps 1)).mul (gaps 2))

end Cartan.FoldedContactDensitySmoothEval

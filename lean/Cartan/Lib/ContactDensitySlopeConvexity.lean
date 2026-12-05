import Cartan.Defs
import Cartan.Lib.EulerSupportQuadratic

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Cartan.ContactDensitySlopeConvexity

theorem hess_nonneg_of_midpoint {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {density : Space → ℝ} {site velocity : Space} (smooth : ContDiffAt ℝ 2 density site)
    (midpoint : ∀ᶠ step : ℝ in 𝓝 0, 2 * density site ≤
      density (site + step • velocity) + density (site + step • -velocity)) :
    0 ≤ EulerSupportQuadratic.hess density site velocity velocity := by
  let test := fun step : ℝ => -(density (site + step • velocity) + density (site + step • -velocity))
  have maximum : IsLocalMax test 0 := by
    filter_upwards [midpoint] with step bound
    simpa [test, two_mul] using neg_le_neg bound
  obtain ⟨leftLine, leftSecond⟩ := Calculus.line_second' density site velocity smooth
  obtain ⟨rightLine, rightSecond⟩ := Calculus.line_second' density site (-velocity) smooth
  have cont : ContinuousAt test 0 :=
    ((leftLine.self_of_nhds.add rightLine.self_of_nhds).neg).continuousAt
  have first : deriv test =ᶠ[𝓝 0] fun step => -(fderiv ℝ density (site + step • velocity) velocity +
      fderiv ℝ density (site + step • -velocity) (-velocity)) := by
    filter_upwards [leftLine, rightLine] with step left right using (left.add right).neg.deriv
  have sign := RegularLevel.second_deriv_nonpos maximum cont
  rw [first.deriv_eq] at sign
  have result : -(EulerSupportQuadratic.hess density site velocity velocity +
      EulerSupportQuadratic.hess density site (-velocity) (-velocity)) ≤ 0 :=
    (leftSecond.add rightSecond).neg.deriv ▸ sign
  simp only [map_neg, neg_apply, neg_neg] at result
  linarith

private abbrev Columns := WithLp 2 (Vec 3 × Vec 3)

private def columns (time angle : Vec 3) : Columns := WithLp.toLp 2 (angle, crossVec time angle)

private theorem columns_norm (time angle : Vec 3) :
    √((1 + ‖time‖ ^ 2) * ‖angle‖ ^ 2 - ⟪time, angle⟫_ℝ ^ 2) = ‖columns time angle‖ := by
  have dot (first second : Vec 3) : first.ofLp ⬝ᵥ second.ofLp = ⟪first, second⟫_ℝ := by
    rw [real_inner_comm second first, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have cross := cross_dot_cross time.ofLp angle.ofLp time.ofLp angle.ofLp
  change (crossVec time angle).ofLp ⬝ᵥ (crossVec time angle).ofLp = _ at cross
  simp only [dot, real_inner_self_eq_norm_sq, real_inner_comm angle time] at cross
  rw [WithLp.prod_norm_eq_of_L2]
  change _ = √(‖angle‖ ^ 2 + ‖crossVec time angle‖ ^ 2)
  rw [cross, real_inner_comm angle time]
  congr 1
  ring

private theorem cross_expand (time angle normal : Vec 3) (radial angular : ℝ) :
    crossVec (time + radial • normal) (angle + angular • normal) =
      crossVec time angle + angular • crossVec time normal + radial • crossVec normal angle := by
  simp [crossVec, map_add, map_smul, cross_self, add_assoc]
  abel

private theorem columns_midpoint (time angle normal : Vec 3) (radial angular : ℝ) :
    2 * ‖columns time angle‖ ≤ ‖columns (time + radial • normal) (angle + angular • normal)‖ +
      ‖columns (time + -radial • normal) (angle + -angular • normal)‖ := by
  have sum : columns (time + radial • normal) (angle + angular • normal) +
      columns (time + -radial • normal) (angle + -angular • normal) = (2 : ℝ) • columns time angle := by
    apply (WithLp.equiv 2 (Vec 3 × Vec 3)).injective
    apply Prod.ext
    · change (angle + angular • normal) + (angle + -angular • normal) = (2 : ℝ) • angle
      rw [neg_smul, two_smul]; abel
    · change crossVec _ _ + crossVec _ _ = (2 : ℝ) • crossVec time angle
      rw [cross_expand, cross_expand]
      simp only [neg_smul, two_smul]; abel
  simpa only [sum, norm_smul, Real.norm_ofNat] using norm_add_le
    (columns (time + radial • normal) (angle + angular • normal))
    (columns (time + -radial • normal) (angle + -angular • normal))

theorem midpoint (points : Field (Vec 3)) (param time label height radial angular dx dz : ℝ)
    (nonnegative : 0 ≤ timeWeight param time / timeRate param time *
      ∏ index : Fin 3, sliceGap (parallelSlice points time label height) index) :
    2 * contactDensity points param time label height radial angular ≤
      contactDensity points param time label height (radial + dx) (angular + dz) +
      contactDensity points param time label height (radial - dx) (angular - dz) := by
  let vertical := deriv (parallelSlice points time label) height
  let surface := fun xx zz => parallelSlice points xx zz height
  let rate := timeRate param time
  let timeCol := fun slope : ℝ => rate • (derivAxis 0 surface time label + slope • vertical)
  let angleCol := fun slope : ℝ => derivAxis 1 surface time label + slope • vertical
  let weight := timeWeight param time / rate * ∏ index : Fin 3, sliceGap (surface time label) index
  have factor (sx sz : ℝ) : contactDensity points param time label height sx sz =
      weight * ‖columns (timeCol sx) (angleCol sz)‖ := by
    unfold contactDensity
    dsimp only
    rw [columns_norm]
    change _ = (_ * _) * _
    ring
  have timeAdd (slope : ℝ) : timeCol (radial + slope) = timeCol radial + (rate * slope) • vertical := by
    dsimp only [timeCol]; module
  have angleAdd (slope : ℝ) : angleCol (angular + slope) = angleCol angular + slope • vertical := by
    dsimp only [angleCol]; module
  have bound := mul_le_mul_of_nonneg_left (columns_midpoint (timeCol radial) (angleCol angular) vertical (rate * dx) dz)
    (show 0 ≤ weight from nonnegative)
  simp only [factor, sub_eq_add_neg, timeAdd, angleAdd, mul_neg]
  linarith only [bound]

end Cartan.ContactDensitySlopeConvexity

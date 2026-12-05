import Cartan.Lib.AxialSupportNeighborhood
import Cartan.Lib.SignedEulerContact

noncomputable section

open Set Filter Topology

namespace Cartan.AxialLiftedSupportComparison

open FoldedAxialBarrierContact SignedEulerContact

variable {Space Index : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space] [Fintype Index] [DecidableEq Index]

theorem euler_continuous (axes : Index → Space) {density : State Space Index → ℝ} {field : Space → ℝ} {base : Space}
    (smooth : ContDiffAt ℝ 2 field base) (integrand : ContDiffAt ℝ 2 density (jet axes field base)) :
    ContinuousAt (euler axes density field) base := by
  have jetSmooth : ContDiffAt ℝ 1 (jet axes field) base := by
    refine contDiffAt_id.prodMk ((smooth.of_le (by decide)).prodMk (contDiffAt_pi.mpr ?_))
    intro index
    exact (ContinuousLinearMap.apply ℝ ℝ (axes index)).contDiff.contDiffAt.comp base
      (smooth.fderiv_right_succ (n := 1))
  have full := (integrand.fderiv_right_succ (n := 1)).comp base jetSmooth
  have term (index : Index) : ContinuousAt (fun site => fderiv ℝ
      (fun arg => fderiv ℝ density (jet axes field arg) (vertical index)) site (axes index)) base := by
    have flux := (ContinuousLinearMap.apply ℝ ℝ (vertical index : State Space Index)).contDiff.contDiffAt.comp base full
    exact (ContinuousLinearMap.apply ℝ ℝ (axes index)).continuous.continuousAt.comp
      (flux.fderiv_right_succ (n := 0)).continuousAt
  apply ContinuousAt.sub
  · fun_prop
  · exact (ContinuousLinearMap.apply ℝ ℝ ((0,1,0) : State Space Index)).continuous.continuousAt.comp full.continuousAt

theorem regular_of_germ {site : ℝ × ℝ} (inside : site ∈ collar) {property : ℝ × ℝ → Prop}
    (nearby : ∀ᶠ other in 𝓝[collar] site, 0 < other.1 → other.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) → property other)
    {slack : ℝ} (positive : 0 < slack) :
    ∃ time label, regular time label ∧ dist (Real.exp time,label) site < slack ∧ property (Real.exp time,label) := by
  obtain ⟨radius,radiusPos,ball⟩ := Metric.mem_nhdsWithin_iff.mp nearby
  obtain ⟨time,label,reg,near⟩ := AxialSupportNeighborhood.regular_near inside (lt_min positive radiusPos)
  have box : (Real.exp time,label) ∈ collar := ⟨⟨(Real.exp_pos _).le,reg.1⟩,⟨reg.2.1.le,reg.2.2.le⟩⟩
  exact ⟨time,label,reg,near.trans_le (min_le_left ..),ball ⟨near.trans_le (min_le_right ..),box⟩ (Real.exp_pos _) reg.2⟩

theorem witness (axes : Index → Space) {density : State Space Index → ℝ} {foot : Space → ℝ × ℝ}
    {sectionAt : ℝ × ℝ → Space} {value : ℝ × ℝ → ℝ} {amp : ℝ} {site : ℝ × ℝ}
    (support : Supports value amp site) (nonzero : amp ≠ 0)
    (baseFoot : foot (sectionAt site) = site) (footNear : ∀ᶠ base in 𝓝 (sectionAt site), foot base ∈ collar)
    (sectionLimit : ContinuousWithinAt sectionAt collar site)
    (upperSmooth : ContDiffAt ℝ 2 (fun base => value (foot base)) (sectionAt site))
    (trialSmooth : ContDiffAt ℝ 2 (fun base => amp * profile (foot base).1) (sectionAt site))
    (lagSmooth : ContDiffAt ℝ 2 density (jet axes (fun base => amp * profile (foot base).1) (sectionAt site)))
    (elliptic : ∀ slope : Index → ℝ, let state := jet axes (fun base => amp * profile (foot base).1) (sectionAt site)
      0 ≤ EulerSupportQuadratic.hess density state (0,0,slope) (0,0,slope))
    {factor : Space → ℝ} (factorCont : ContinuousAt factor (sectionAt site)) (factorSign : 0 ≤ factor (sectionAt site))
    {difference : Field ℝ} (agreement : ∀ᶠ other in 𝓝[collar] site,
      0 < other.1 → other.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) →
      difference (Real.log other.1) other.2 = factor (sectionAt other) *
        (euler axes density (fun base => value (foot base)) (sectionAt other) -
          euler axes density (fun base => amp * profile (foot base).1) (sectionAt other)))
    {slack : ℝ} (positive : 0 < slack) :
    ∃ time label, regular time label ∧ dist (Real.exp time,label) site < slack ∧ amp * difference time label < slack := by
  let upper := fun base => value (foot base)
  let trialField := fun base => amp * profile (foot base).1
  let origin := sectionAt site
  have touch : upper origin = trialField origin := by simpa [upper,trialField,origin,baseFoot] using support.2.2.1
  have maximum : IsLocalMax (fun arg => amp * (upper arg - trialField arg)) origin := by
    filter_upwards [footNear] with arg box
    rw [touch, sub_self, mul_zero]
    exact support.2.2.2 (foot arg) box
  have order := signed_order axes nonzero touch maximum upperSmooth trialSmooth lagSmooth elliptic
  have first := EulerSupportQuadratic.signed_first nonzero maximum (upperSmooth.differentiableAt (by decide))
    (trialSmooth.differentiableAt (by decide))
  have same : jet axes upper origin = jet axes trialField origin := by simp only [jet,touch,first]
  let lifted := fun arg => factor arg * (amp * (euler axes density upper arg - euler axes density trialField arg))
  have cont : ContinuousAt lifted origin := factorCont.mul (continuousAt_const.mul
    ((euler_continuous axes upperSmooth (same ▸ lagSmooth)).sub (euler_continuous axes trialSmooth lagSmooth)))
  have strict : lifted origin < slack := (mul_nonpos_of_nonneg_of_nonpos factorSign order).trans_lt positive
  have small : ∀ᶠ other in 𝓝[collar] site, lifted (sectionAt other) < slack :=
    sectionLimit.tendsto.eventually (cont.eventually_lt continuousAt_const strict)
  have inside : site ∈ collar := ⟨⟨support.1.1,support.1.2.le⟩,⟨support.2.1.1.le,support.2.1.2⟩⟩
  have germ : ∀ᶠ other in 𝓝[collar] site, 0 < other.1 → other.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) →
      amp * difference (Real.log other.1) other.2 < slack := by
    filter_upwards [agreement, small] with other eqn bound hr hl
    rw [eqn hr hl, mul_left_comm]
    exact bound
  obtain ⟨time,label,reg,near,bound⟩ := regular_of_germ inside germ positive
  exact ⟨time,label,reg,near,by simpa only [Real.log_exp] using bound⟩

end Cartan.AxialLiftedSupportComparison

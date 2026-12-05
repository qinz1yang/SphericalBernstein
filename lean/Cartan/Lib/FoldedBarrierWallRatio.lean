import Cartan.Lib.FoldedBarrierFittedRegularity
import Cartan.Lib.ParameterizedWallSecants

noncomputable section

namespace Cartan.FoldedBarrierWallRatio

open Set Filter Topology FoldedBarrierRawEuler FoldedBarrierFittedRegularity ParameterizedWallSecants

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]

theorem continuous_ratio {top bottom : Base × ℝ → ℝ} {center : Base} {label reserve : ℝ}
    (inside : label ∈ Icc (0 : ℝ) wall) (positive : 0 < reserve)
    (tn : ContDiffAt ℝ 1 top (center,label)) (dn : ContDiffAt ℝ 1 bottom (center,label))
    (lower : ∀ᶠ z in 𝓝[Ioo 0 wall] label, reserve * Real.cos (3 * z) ≤ bottom (center,z))
    (atWall : label = wall → bottom (center,wall) = 0) :
    ∃ ratio : Base × ℝ → ℝ, ContinuousAt ratio (center,label) ∧ ∀ point : Base × ℝ,
      point.2 ∈ Ioo 0 wall → (label = wall → top (point.1,wall) = 0 ∧ bottom (point.1,wall) = 0) →
      ratio point = top point / bottom point := by
  let _ := label_limit inside
  have inc : ContinuousAt (fun z : ℝ => (center,z)) label := by fun_prop
  by_cases meets : label = wall
  · subst label
    let nt := fderiv ℝ top (center,wall) (0,1)
    let dt := fderiv ℝ bottom (center,wall) (0,1)
    let num := quotient top wall nt
    let den := quotient bottom wall dt
    have numCont : ContinuousAt num (center,wall) := continuous_at_wall tn
    have denCont : ContinuousAt den (center,wall) := continuous_at_wall dn
    have atDen : den (center,wall) = dt := by simp [den, quotient]
    let sites := 𝓝[Ioo 0 wall] wall
    have limDen : Tendsto (fun z => den (center,z)) sites (𝓝 dt) := by
      rw [← atDen]; exact (denCont.comp (f := fun z => (center,z)) inc).tendsto.mono_left nhdsWithin_le_nhds
    have cosWall : Real.cos (3 * wall) = 0 := by rw [show 3 * wall = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have dc : HasDerivAt (fun z : ℝ => Real.cos (3 * z)) (-3) wall := by
      convert ((hasDerivAt_id' wall).const_mul 3).cos using 1
      rw [show 3 * wall = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
    have cLim : Tendsto (fun z => Real.cos (3*z) / (z-wall)) sites (𝓝 (-3)) := by
      have within : sites ≤ 𝓝[≠] wall := nhdsWithin_mono _ (fun z (hz : z ∈ Ioo 0 wall) => hz.2.ne)
      rw [show (fun z => Real.cos (3*z) / (z-wall)) = slope (fun z => Real.cos (3*z)) wall from
        funext fun z => by rw [slope_def_field, cosWall, sub_zero]]
      exact dc.tendsto_slope.mono_left within
    have ord : dt ≤ reserve * (-3) := by
      apply le_of_tendsto_of_tendsto limDen (tendsto_const_nhds.mul cLim)
      filter_upwards [lower, self_mem_nhdsWithin] with z bound hz
      change quotient bottom wall dt (center,z) ≤ reserve * (Real.cos (3*z) / (z-wall))
      rw [quotient, if_neg hz.2.ne, atWall rfl, sub_zero, ← mul_div_assoc]
      exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr hz.2.le) bound
    have nz : den (center,wall) ≠ 0 := by rw [atDen]; linarith only [positive, ord]
    refine ⟨fun point => num point / den point, numCont.div denCont nz, ?_⟩
    intro point hp wallValues
    obtain ⟨hn,hd⟩ := wallValues rfl
    simp only [num, den, quotient, hp.2.ne, ite_false, hn, hd, sub_zero]
    exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hp.2.ne) _ _
  · have cCont : ContinuousAt (fun z : ℝ => reserve * Real.cos (3*z)) label := by fun_prop
    have dCont := dn.continuousAt.comp (f := fun z : ℝ => (center,z)) inc
    have bd := le_of_tendsto_of_tendsto (cCont.tendsto.mono_left nhdsWithin_le_nhds)
      (dCont.tendsto.mono_left nhdsWithin_le_nhds) lower
    have cp : 0 < Real.cos (3 * label) := by
      apply Real.cos_pos_of_mem_Ioo
      have lo := inside.1
      have hi : label < Real.pi / 6 := inside.2.lt_of_ne meets
      constructor <;> linarith [Real.pi_pos]
    exact ⟨fun point => top point / bottom point, tn.continuousAt.div dn.continuousAt ((mul_pos positive cp).trans_le bd).ne', fun _ _ _ => rfl⟩

end Cartan.FoldedBarrierWallRatio

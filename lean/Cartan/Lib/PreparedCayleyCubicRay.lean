import Cartan.Lib.PreparedCayleyCubicInverse
import Cartan.Lib.FoldedCubicNormalCoefficients
import Cartan.Lib.FoldedCubicMatrixRay

noncomputable section

open Set Function Real Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.PreparedCayleyCubicRay

open Folded FoldedCenterPreparation FoldedSixJetRowChart FoldedCubicMeridianFrame
open FoldedCubicNormalCoefficients PreparedCayleyCubicCoefficients
open FoldedSixJetInverseChart FoldedSlabRayCoordinates FoldedCubicMatrixRay

set_option backward.isDefEq.respectTransparency false

private theorem phase_rate (label : ℝ) : HasDerivAt phase (3 * cos (3 * label)) label := by
  unfold FoldedCubicMeridianFrame.phase
  simpa only [mul_comm (cos (3 * label)) 3] using (hasDerivAt_const_mul 3 (x := label)).sin

theorem cross_from_rate (label : ℝ) (field : ℝ → Vec 3) (delta : Vec 3)
    (rate : HasDerivAt field ((3 * cos (3 * label)) • delta) label) :
    crossVec (place label (field label)) (deriv (fun angle => place angle (field angle)) label) =
      place label (normalRaw (phase label) (field label) delta) := by
  let site : Plane := (0,phase label)
  let lin : Plane →L[ℝ] Vec 3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight delta
  let affine := fun arg : Plane => field label + lin (arg - site)
  have smooth : ContDiff ℝ ∞ affine := contDiff_const.add (lin.contDiff.comp (contDiff_id.sub contDiff_const))
  have atSite : affine site = field label := by simp [affine]
  have hd : HasFDerivAt affine lin site := by
    simpa only [affine,Function.comp_def,ContinuousLinearMap.comp_id,id_eq] using
      ((lin.hasFDerivAt.comp site ((hasFDerivAt_id site).sub_const site)).const_add (field label))
  have slopeEq : slope affine site = delta := by
    unfold FoldedCubicNormalCoefficients.slope
    rw [hd.hasFDerivWithinAt.fderivWithin (strip_unique _ (phase_mem _ _))]
    simp [lin]
  have path := (hasDerivAt_const label (0 : ℝ)).prodMk (phase_rate label)
  have affRate : HasDerivAt (fun angle => affine (0,phase angle)) ((3 * cos (3 * label)) • delta) label := by
    change HasDerivAt (affine ∘ fun angle => (0,phase angle)) (lin (0,3 * cos (3 * label))) label
    exact hd.comp_hasDerivAt label path
  let combine := fun arg : ℝ × Vec 3 => place arg.1 arg.2
  have reg : ContDiff ℝ 1 combine := by
    apply (contDiff_piLp 2).mpr
    intro index
    fin_cases index <;> simp [combine,place] <;> fun_prop
  have first := (reg.differentiable (by decide) (label,field label)).hasFDerivAt.comp_hasDerivAt label ((hasDerivAt_id label).prodMk rate)
  have second := (reg.differentiable (by decide) (label,field label)).hasFDerivAt.comp_hasDerivAt_of_eq label
    ((hasDerivAt_id label).prodMk affRate) (Prod.ext rfl atSite.symm)
  have equal : deriv (fun angle => place angle (field angle)) label = deriv (fun angle => place angle (affine (0,phase angle))) label := first.deriv.trans second.deriv.symm
  have formula := cross_eq smooth.contDiffOn 0 label
  dsimp only at formula
  change crossVec (place label (affine site)) _ = place label (normalRaw _ (affine site) (slope affine site)) at formula
  rw [atSite,slopeEq] at formula
  rwa [equal]

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

theorem coefficients_model {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {site : Plane} (member : site ∈ strip) :
    ∃ center normal : Joint → Vec 3, ContDiffAt ℝ 6 center (0,site) ∧ ContDiffAt ℝ 5 normal (0,site) ∧
      ∀ᶠ arg in 𝓝 (0,site), SectionBuffer (sectionAt data param arg.1) → ∀ label, phase label = arg.2.2 →
        place label (center arg) = points data param arg.1 arg.2.1 label ∧
        place label (normal arg) = sliceNormal (points data param arg.1) arg.2.1 label := by
  obtain ⟨center,cs,ca⟩ := PreparedCayleyCubicInverse.center_model tube member
  let origin : Joint := (0,site)
  let delta := fun arg => fderiv ℝ center arg ((0,0,1) : Joint)
  have ds : ContDiffAt ℝ 5 delta origin := (cs.fderiv_right (m := 5) (by decide)).clm_apply contDiffAt_const
  let raw := fun arg : Joint => normalRaw arg.2.2 (center arg) (delta arg)
  have rs : ContDiffAt ℝ 5 raw origin := by
    have cEntries := (contDiffAt_piLp 2).mp (cs.of_le (by decide : (5 : WithTop ℕ∞) ≤ 6))
    have dEntries := (contDiffAt_piLp 2).mp ds
    apply (contDiffAt_piLp 2).mpr
    intro index
    fin_cases index <;> simp [raw,normalRaw,transverseRate,radialRate] <;> fun_prop
  have crosses : ∀ᶠ arg : Joint in 𝓝 origin, SectionBuffer (sectionAt data param arg.1) → ∀ label, phase label = arg.2.2 →
      place label (raw arg) = crossVec (points data param arg.1 arg.2.1 label) (deriv (points data param arg.1 arg.2.1) label) := by
    filter_upwards [ca.eventually_nhds,cs.eventually (by decide)] with arg near regular allowed label same
    let path := fun angle => (arg.1,arg.2.1,phase angle)
    have atLabel : path label = arg := by simp only [path,same,Prod.mk.eta]
    have pathRate : HasDerivAt path ((3 * cos (3 * label)) • ((0,0,1) : Joint)) label := by
      simpa only [path,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one,mul_zero] using
        (hasDerivAt_const label arg.1).prodMk ((hasDerivAt_const label arg.2.1).prodMk (phase_rate label))
    have rate := (regular.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq label pathRate atLabel.symm
    rw [map_smul] at rate
    have eqn := cross_from_rate label (fun angle => center (path angle)) (delta arg) rate
    have germ : (fun angle => place angle (center (path angle))) =ᶠ[𝓝 label] points data param arg.1 arg.2.1 := by
      have tends : Tendsto path (𝓝 label) (𝓝 arg) := atLabel ▸ pathRate.continuousAt.tendsto
      filter_upwards [tends near] with angle h using h allowed angle rfl
    simp only [atLabel,← same,raw] at eqn ⊢
    rw [← germ.deriv_eq,← (near.self_of_nhds allowed label same)]
    exact eqn.symm
  obtain ⟨label,hl,he⟩ := exists_phase member.2
  have zeroBuffer : SectionBuffer (sectionAt data param 0) := by
    simpa only [sectionAt,rowsAt_zero] using FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have baseEq := crosses.self_of_nhds zeroBuffer label he
  change place label (raw origin) = crossVec (points data param 0 site.1 label) (deriv (points data param 0 site.1) label) at baseEq
  rw [points_zero] at baseEq
  have chart := Proof.folded_square_reference_chart data param tube (FoldedRadialRowSection.fitted_descent tube)
  have nz := FoldedBarrierFittedRegularity.cross_ne tube chart site.1 hl
  have positive : 0 < lengthSq site.2 (raw origin) := by
    rw [← he,← place_norm_sq,baseEq]; exact sq_pos_of_pos (norm_pos_iff.mpr nz)
  have entries := (contDiffAt_piLp 2).mp rs
  have square : ContDiffAt ℝ 5 (fun arg : Joint => lengthSq arg.2.2 (raw arg)) origin :=
    (((entries 0).pow 2).add ((contDiffAt_const.sub ((contDiffAt_snd.comp origin contDiffAt_snd).pow 2)).mul ((entries 1).pow 2))).add ((entries 2).pow 2)
  refine ⟨center,fun arg => normalize arg.2.2 (raw arg),cs,((square.sqrt positive.ne').inv (sqrt_pos.mpr positive).ne').smul rs,?_⟩
  filter_upwards [ca,crosses] with arg cEq nEq allowed label same
  exact ⟨cEq allowed label same, by rw [← same,place_normalize,nEq allowed label same]; rfl⟩

end Cartan.PreparedCayleyCubicRay

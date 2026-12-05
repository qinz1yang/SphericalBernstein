import Cartan.Lib.FoldedSignedParallelCoordinates

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Cartan.FoldedCompactChartRecovery

section Inverse

variable {Source Target : Type*} [NormedAddCommGroup Source] [NormedSpace ℝ Source] [FiniteDimensional ℝ Source]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target] [FiniteDimensional ℝ Target]

theorem local_recovery {chart : Source → Target} {base : Source}
    (regular : ∀ᶠ source in 𝓝 base, ContDiffAt ℝ ∞ chart source) (injective : Injective (fderiv ℝ chart base)) :
    ∃ recover : Target → Source, recover (chart base) = base ∧
      (∀ᶠ point in 𝓝 (chart base), ContDiffAt ℝ ∞ recover point) ∧ ∀ᶠ source in 𝓝 base, recover (chart source) = source := by
  let proj := (fderiv ℝ chart base).toLinearMap.leftInverse.toContinuousLinearMap
  let coord := proj ∘ chart
  have hs (x : Source) (h : ContDiffAt ℝ ∞ chart x) : ContDiffAt ℝ ∞ coord x := proj.contDiff.contDiffAt.comp x h
  have near := regular.mono hs
  have smooth := near.self_of_nhds
  have hd : HasFDerivAt coord (ContinuousLinearEquiv.refl ℝ Source : Source →L[ℝ] Source) base := by
    have dh := proj.hasFDerivAt.comp base (regular.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    convert dh using 1
    apply ContinuousLinearMap.ext
    intro vec
    exact (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr injective) vec).symm
  let inv := smooth.toOpenPartialHomeomorph coord hd (by simp)
  have memSource : base ∈ inv.source := smooth.mem_toOpenPartialHomeomorph_source hd (by simp)
  have memTarget : coord base ∈ inv.target := inv.map_source memSource
  have recovered : inv.symm (coord base) = base := inv.left_inv memSource
  have inverseAt : (fderiv ℝ coord base).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ Source, hd.fderiv.symm⟩
  have invertibles := (smooth.continuousAt_fderiv (by simp)).tendsto.eventually inverseAt.eventually_nhds
  have invLimit := (inv.continuousAt_symm memTarget).tendsto
  rw [recovered] at invLimit
  have invRegular : ∀ᶠ y in 𝓝 (coord base), ContDiffAt ℝ ∞ inv.symm y := by
    filter_upwards [inv.open_target.mem_nhds memTarget, invLimit.eventually near, invLimit.eventually invertibles] with y hy hreg he
    obtain ⟨equiv, eq⟩ := he
    apply inv.contDiffAt_symm (f₀' := equiv) hy _ hreg
    rw [eq]
    exact (hreg.differentiableAt (by simp)).hasFDerivAt
  refine ⟨inv.symm ∘ proj, recovered, ?_, ?_⟩
  · filter_upwards [proj.continuous.continuousAt.tendsto.eventually invRegular] with y hy
    exact hy.comp y proj.contDiff.contDiffAt
  · filter_upwards [inv.open_source.mem_nhds memSource] with x hx
    exact inv.left_inv hx

theorem compact_recovery {chart : Source → Target} {domain : Set Source} (compact : IsCompact domain)
    (continuous : ContinuousOn chart domain) (unique : InjOn chart domain) {base : Source} (inside : base ∈ domain)
    (regular : ∀ᶠ source in 𝓝 base, ContDiffAt ℝ ∞ chart source) (injective : Injective (fderiv ℝ chart base)) :
    ∃ recover : Target → Source, ∃ region ∈ 𝓝 (chart base), IsOpen region ∧ ContDiffOn ℝ ∞ recover region ∧
      ∀ source ∈ domain, chart source ∈ region → recover (chart source) = source := by
  obtain ⟨recover, _, smooth, localLeft⟩ := local_recovery regular injective
  obtain ⟨s, hs, os, bs⟩ := eventually_nhds_iff.mp localLeft
  obtain ⟨u, hu, ou, bu⟩ := eventually_nhds_iff.mp smooth
  have outsideClosed : IsClosed (chart '' (domain \ s)) :=
    ((compact.diff os).image_of_continuousOn (continuous.mono sdiff_subset)).isClosed
  have avoids : chart base ∉ chart '' (domain \ s) := by
    rintro ⟨x, hx, eq⟩
    exact hx.2 (unique hx.1 inside eq ▸ bs)
  let region := u ∩ (chart '' (domain \ s))ᶜ
  have openRegion : IsOpen region := ou.inter outsideClosed.isOpen_compl
  refine ⟨recover, region, openRegion.mem_nhds ⟨bu, avoids⟩, openRegion,
    fun y hy => (hu y hy.1).contDiffWithinAt, ?_⟩
  intro source member image
  apply hs
  by_contra miss
  exact image.2 ⟨source, ⟨member, miss⟩, rfl⟩

end Inverse

open Folded FoldedCenterPreparation FoldedSignedAxialSlice FoldedSignedParallelCoordinates FoldedMeridianFrenet

def compactDomain (radius : ℝ) := Icc (-radius) radius ×ˢ FoldedSquareTube.rectangle

private theorem chart_regular_of_germs {points : Field (Vec 3)} (pos : Parameter)
    (regulars : ∀ᶠ p in 𝓝 (pos.1, pos.2.1), ContDiffAt ℝ ∞ (uncurry points) p)
    (unitCurve : ∀ᶠ arg in 𝓝 pos.2.1, ‖points pos.1 arg‖ = 1) (speed : deriv (points pos.1) pos.2.1 ≠ 0)
    (parallelSpeed : deriv (fun arg => parallelSlice points pos.1 arg pos.2.2) pos.2.1 ≠ 0) :
    (∀ᶠ point in 𝓝 pos, ContDiffAt ℝ ∞ (chart points) point) ∧ Injective (fderiv ℝ (chart points) pos) := by
  let proj := fun arg : Parameter => (arg.1, arg.2.1)
  have regular := regulars.self_of_nhds
  have curveReg := regular.comp (f := fun arg : ℝ => (pos.1, arg)) pos.2.1 (contDiffAt_const.prodMk contDiffAt_id)
  have nz := cross_ne_zero unitCurve.self_of_nhds (perp_unit_of_germ (curveReg.differentiableAt (by simp)) unitCurve)
    speed
  have crossReg := cross_smooth regular (FoldedRoundSectionRegularity.partial_smooth regular 1)
  have cs : ContinuousAt proj pos := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have nearCross : ∀ᶠ p : Parameter in 𝓝 pos, crossVec (points p.1 p.2.1) (deriv (points p.1) p.2.1) ≠ 0 :=
    cs.tendsto.eventually (crossReg.continuousAt.eventually_ne nz)
  refine ⟨?_, chart_injective_derivative pos.1 pos.2.1 pos.2.2 regular unitCurve speed parallelSpeed⟩
  filter_upwards [cs.tendsto.eventually regulars, nearCross] with p hp hn
  exact chart_smooth _ _ _ hp hn

theorem signed_chart_regular {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows)) (pos : Parameter)
    (rad : pos.1 ^ 2 < 1) (lab : pos.2.1 ∈ FoldedSquareTube.labels) (height : |pos.2.2| ≤ 1 / 2 ^ 18) :
    (∀ᶠ point in 𝓝 pos, ContDiffAt ℝ ∞ (chart (signedAngular data rows)) point) ∧
      Injective (fderiv ℝ (chart (signedAngular data rows)) pos) := by
  apply chart_regular_of_germs pos _ (.of_forall (angular_unit tube rows cap buffer rad))
    (speed_signed buffer rad lab) (stretch_signed buffer rad lab height)
  filter_upwards [(isOpen_lt (continuous_fst.pow 2) continuous_const).mem_nhds rad] with p hp
  exact signedAngular_smooth tube rows cap buffer hp p.2

theorem recover_signed_chamber {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {radius : ℝ} (small : radius < 1) {pos : Parameter} (member : pos ∈ compactDomain radius) :
    let tubeMap := chart (signedAngular data rows)
    ∃ recover : (ℝ × Vec 3) → Parameter, ∃ region ∈ 𝓝 (tubeMap pos), IsOpen region ∧ ContDiffOn ℝ ∞ recover region ∧
      ∀ source ∈ compactDomain radius, tubeMap source ∈ region → recover (tubeMap source) = source := by
  have bounds {p : Parameter} (inside : p ∈ compactDomain radius) : p.1 ^ 2 < 1 ∧ p.2 ∈ FoldedSquareTube.rectangle := by
    refine ⟨?_, inside.2⟩
    have absBound := (abs_le.mpr inside.1).trans_lt small
    simpa only [one_pow] using (sq_lt_sq.mpr (by rwa [abs_one] : |p.1| < |(1 : ℝ)|))
  have good {p : Parameter} (inside : p ∈ compactDomain radius) := signed_chart_regular tube rows cap buffer p (bounds inside).1
    inside.2.1 (abs_le.mpr inside.2.2)
  exact compact_recovery (chart := chart (signedAngular data rows)) (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    (fun p hp => (good hp).1.self_of_nhds.continuousAt.continuousWithinAt)
    ((chart_injOn buffer).mono (fun _ hp => bounds hp)) member (good member).1 (good member).2

end Cartan.FoldedCompactChartRecovery

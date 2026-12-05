import Cartan.Lib.FittedSquareDifferentials

noncomputable section

open Set Filter Topology

namespace Cartan.FittedSquareInverse

open FittedSquareModel FittedSquareLevels FoldedSquareTube

theorem local_chart {data : MovingData} {param square : ℝ} (tube : Folded.BufferedTube data param)
    (mem : square ∈ Ico (0:ℝ) 1) (label : ℝ) :
    ∃ chart : ℝ × ℝ → Vec 3, ContDiffAt ℝ 2 chart (square, label) ∧
      ∀ᶠ arg : ℝ × ℝ in 𝓝 (square, label), 0 ≤ arg.1 → fittedPoints data param arg.1 arg.2 = chart arg := by
  let radial := squareRoot data param square label
  let site := (square, label)
  let base := (site, radial)
  let func := fun arg : (ℝ × ℝ) × ℝ => level data param arg.2 arg.1.2 - arg.1.1
  have root := squareRoot_spec tube mem label
  have hm : radial ∈ Icc (0:ℝ) 1 := ⟨root.1.1.le, root.1.2⟩
  obtain ⟨factorDiff, rawDiff⟩ := FittedSquareDifferentials.regular (point := (radial,label)) tube root.1
  have smoothLevel : ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => level data param arg.1 arg.2) (radial,label) :=
    (contDiffAt_const.sub contDiffAt_fst).mul (factorDiff.pow 2)
  have regular : ContDiffAt ℝ 2 func base :=
    (smoothLevel.comp base (contDiffAt_snd.prodMk (contDiffAt_snd.comp base contDiffAt_fst))).sub
      (contDiffAt_fst.comp base contDiffAt_fst)
  have zero : func base = 0 := sub_eq_zero.mpr ((level_eq data param label hm).trans root.2.1)
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let diff := fderiv ℝ func base ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  let fiber := fun arg => level data param arg label - square
  have partialDeriv : HasFDerivAt fiber diff radial :=
    (regular.differentiableAt hn).hasFDerivAt.comp radial (hasFDerivAt_prodMk_right site radial)
  have hneg := (radial_facts tube label hm).2.2
  have df := (differentiableWithinAt_of_derivWithin_ne_zero hneg.ne).hasDerivWithinAt
  have dg : HasDerivWithinAt (fun arg => level data param arg label) _ (Icc 0 1) radial :=
    df.congr (fun arg ha => level_eq data param label ha) (level_eq data param label hm)
  have hne : deriv fiber radial ≠ 0 := by
    rw [← partialDeriv.differentiableAt.derivWithin (uniqueDiffOn_Icc_zero_one radial hm)]
    exact ((dg.sub_const square).derivWithin (uniqueDiffOn_Icc_zero_one radial hm)).trans_ne hneg.ne
  have he := partialDeriv.differentiableAt.hasDerivAt.hasFDerivAt_equiv hne
  have inv : diff.IsInvertible := ⟨_, he.unique partialDeriv⟩
  let branch := regular.implicitFunction hn inv
  have branchDiff : ContDiffAt ℝ 2 branch site := regular.contDiffAt_implicitFunction hn inv
  have atSite : branch site = radial := regular.implicitFunction_apply_self hn inv
  let lift := fun arg : ℝ × ℝ => (branch arg, arg.2)
  have liftDiff : ContDiffAt ℝ 2 lift site := branchDiff.prodMk contDiffAt_snd
  have liftEq : lift site = (radial,label) := Prod.ext atSite rfl
  have nonzero : raw data param radial label ≠ 0 := by
    intro hz
    have hu := fitted_unit tube mem label
    rw [fitted_model data param label tube mem, hz] at hu
    simp [direction] at hu
  let projected := fun arg : ℝ × ℝ => direction (raw data param arg.1 arg.2)
  have projectedDiff : ContDiffAt ℝ 2 projected (radial,label) :=
    ((rawDiff.norm ℝ nonzero).inv (norm_ne_zero_iff.mpr nonzero)).smul rawDiff
  have chartDiff : ContDiffAt ℝ 2 (projected ∘ lift) site := (liftEq ▸ projectedDiff).comp site liftDiff
  refine ⟨projected ∘ lift, chartDiff, ?_⟩
  have factorPos : 0 < axialFactor data param radial label := by
    rw [axialFactor_eq data param label hm]
    exact (radial_facts tube label hm).2.1
  have facCont : ContinuousAt (fun arg : ℝ × ℝ => axialFactor data param (branch arg) arg.2) site :=
    ((liftEq ▸ factorDiff).comp site liftDiff).continuousAt
  have positive := facCont.eventually (lt_mem_nhds (show 0 < axialFactor data param (branch site) site.2 by
    rw [atSite]; exact factorPos))
  have interior := branchDiff.continuousAt.eventually (lt_mem_nhds (show 0 < branch site by rw [atSite]; exact root.1.1))
  have below : ∀ᶠ arg : ℝ × ℝ in 𝓝 site, arg.1 < 1 := continuous_fst.continuousAt (gt_mem_nhds mem.2)
  filter_upwards [positive, interior, below, regular.eventually_apply_implicitFunction hn inv] with arg hfac hrad htop heq
  intro hlow
  have hlevel : level data param (branch arg) arg.2 = arg.1 := sub_eq_zero.mp (heq.trans zero)
  have hprod : 0 ≤ (1-branch arg) * axialFactor data param (branch arg) arg.2 ^ 2 := hlow.trans_eq hlevel.symm
  have hle := nonneg_of_mul_nonneg_left hprod (sq_pos_of_pos hfac)
  have valid : branch arg ∈ Icc (0:ℝ) 1 := ⟨hrad.le, by linarith only [hle]⟩
  have eqroot := (squareRoot_spec tube ⟨hlow, htop⟩ arg.2).2.2 (branch arg) valid
    ((level_eq data param arg.2 valid).symm.trans hlevel)
  rw [fitted_model data param arg.2 tube ⟨hlow, htop⟩, ← eqroot]
  rfl

theorem label_regular {data : MovingData} {param square : ℝ} (tube : Folded.BufferedTube data param)
    (mem : square ∈ Ico (0:ℝ) 1) (label : ℝ) : ContDiffAt ℝ 2 (fittedPoints data param square) label := by
  obtain ⟨chart, regular, agree⟩ := local_chart tube mem label
  have inc : ContDiffAt ℝ 2 (fun angle : ℝ => (square,angle)) label := contDiffAt_const.prodMk contDiffAt_id
  apply (regular.comp label inc).congr_of_eventuallyEq
  have pulled : ∀ᶠ angle in 𝓝 label, 0 ≤ square → fittedPoints data param square angle = chart (square,angle) :=
    inc.continuousAt agree
  exact pulled.mono fun _ h => h mem.1

theorem axial_jet_continuous {data : MovingData} {param square : ℝ} (tube : Folded.BufferedTube data param)
    (mem : square ∈ Ico (0:ℝ) 1) (label : ℝ) :
    ContinuousWithinAt (fun arg => fittedPoints data param arg label) (Ici 0) square ∧
    ContinuousWithinAt (fun arg => deriv (fittedPoints data param arg) label) (Ici 0) square := by
  obtain ⟨chart, regular, agree⟩ := local_chart tube mem label
  have eq : ∀ᶠ arg in 𝓝 square, 0 ≤ arg →
      fittedPoints data param arg =ᶠ[𝓝 label] (fun angle => chart (arg,angle)) :=
    agree.curry_nhds.mono fun _ h hpos => h.mono fun _ he => he hpos
  have eq' : ∀ᶠ arg in 𝓝[Ici 0] square,
      fittedPoints data param arg =ᶠ[𝓝 label] (fun angle => chart (arg,angle)) := eventually_nhdsWithin_iff.mpr eq
  have valueCont : ContinuousAt (fun arg : ℝ => chart (arg,label)) square :=
    regular.continuousAt.comp (f := fun arg : ℝ => (arg,label)) (continuousAt_id.prodMk continuousAt_const)
  have funDiff : ContDiffAt ℝ (1+1) (Function.uncurry (fun (arg angle : ℝ) => chart (arg,angle))) (square,label) := regular
  have derDiff : ContDiffAt ℝ 1 (fun arg : ℝ => deriv (fun angle => chart (arg,angle)) label) square := by
    simpa only [fderiv_apply_one_eq_deriv] using
      (funDiff.fderiv_succ (g := fun _ => label) contDiffAt_const).clm_apply (contDiffAt_const (c := (1:ℝ)))
  exact ⟨valueCont.continuousWithinAt.congr_of_eventuallyEq_of_mem (eq'.mono fun _ h => h.eq_of_nhds) mem.1,
    derDiff.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem (eq'.mono fun _ h => h.deriv_eq) mem.1⟩

end Cartan.FittedSquareInverse

import Cartan.Lib.FittedSquareInverse
import Cartan.Lib.FoldedOrbitGapReflection

noncomputable section

open Set Filter Topology

namespace Cartan.FittedSquareMeridians

open FittedSquareLevels FittedSquareInverse FoldedSquareTube

private abbrev Jet := Vec 3 × Vec 3

private def horizontal (jet : Jet) := jet.1 0 ^ 2 + jet.1 1 ^ 2

private def admissible : Set Jet := {jet | 1 / 16 ≤ horizontal jet} ∩
  {jet | (1 / 2 - 2 * jet.2 2) * horizontal jet ≤ jet.1 0 * jet.2 1 - jet.1 1 * jet.2 0}

private theorem admissible_closed : IsClosed admissible := by
  have left (index : Fin 3) : Continuous (fun jet : Jet => jet.1 index) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) index).continuous.comp continuous_fst
  have right (index : Fin 3) : Continuous (fun jet : Jet => jet.2 index) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) index).continuous.comp continuous_snd
  have radius : Continuous horizontal := ((left 0).pow 2).add ((left 1).pow 2)
  exact (isClosed_le continuous_const radius).inter (isClosed_le
    ((continuous_const.sub (continuous_const.mul (right 2))).mul radius)
    (((left 0).mul (right 1)).sub ((left 1).mul (right 0))))

private theorem jet_of_sheet {points : Field (Vec 3)} {param logq label height : ℝ}
    (sheet : sheetBounds points param logq label height) :
    (points logq label, deriv (points logq) label) ∈ admissible := by
  let jet : Jet := (points logq label, deriv (points logq) label)
  have hr : 1/16 < horizontal jet := sheet.2.2.2.1
  have hd : 1/2 < (jet.1 0 * jet.2 1 - jet.1 1 * jet.2 0) / horizontal jet + 2 * jet.2 2 :=
    sheet.2.2.2.2.1
  exact ⟨hr.le, ((lt_div_iff₀ (lt_trans (by norm_num : (0:ℝ) < 1/16) hr)).mp
    (sub_lt_iff_lt_add.mpr hd)).le⟩

private theorem velocity_ne {jet : Jet} (mem : jet ∈ admissible) : jet.2 ≠ 0 := by
  intro hz
  obtain ⟨horiz, bound⟩ := mem
  change 1/16 ≤ horizontal jet at horiz
  change (1/2 - 2*jet.2 2)*horizontal jet ≤ jet.1 0 * jet.2 1 - jet.1 1 * jet.2 0 at bound
  simp [hz] at bound
  linarith

private theorem positive_jet {data : MovingData} {param square : ℝ} (tube : Folded.BufferedTube data param)
    (mem : square ∈ Ioo (0:ℝ) 1) : ∀ label ∈ Icc (0:ℝ) (Real.pi/6),
    (fittedPoints data param square label, deriv (fittedPoints data param square) label) ∈ admissible := by
  let curve := fittedPoints data param square
  let jet := fun label => (curve label, deriv curve label)
  have maps : MapsTo jet (Ioo (0:ℝ) (Real.pi/6)) admissible := by
    intro label interior
    obtain ⟨logq, eq⟩ := exists_log mem
    have sheet := (tube.regular logq label 0 interior (by norm_num)).1
    change (fittedPoints data param square label, deriv (fittedPoints data param square) label) ∈ admissible
    rw [← eq, fitted_at_log]
    exact jet_of_sheet sheet
  have hcont : ContinuousOn jet (closure (Ioo (0:ℝ) (Real.pi/6))) := by
    intro label _
    have sm : ContDiffAt ℝ 2 curve label := label_regular tube ⟨mem.1.le, mem.2⟩ label
    have dv : ContDiffAt ℝ 1 (deriv curve) label := sm.derivWithin (by norm_num)
    exact (sm.continuousAt.prodMk dv.continuousAt).continuousWithinAt
  have hc := maps.closure_of_continuousOn hcont
  rw [closure_Ioo (show (0:ℝ) ≠ Real.pi/6 by positivity), admissible_closed.closure_eq] at hc
  exact fun _ h => hc h

private theorem nonnegative_immersed {data : MovingData} {param square label : ℝ} (tube : Folded.BufferedTube data param)
    (mem : square ∈ Ico (0:ℝ) 1) (hl : label ∈ Icc (0:ℝ) (Real.pi/6)) :
    deriv (fittedPoints data param square) label ≠ 0 := by
  apply velocity_ne (jet := (fittedPoints data param square label, deriv (fittedPoints data param square) label))
  rcases eq_or_lt_of_le mem.1 with eq | pos
  · subst square
    have := nhdsWithin_Ioi_neBot (a := (0:ℝ)) le_rfl
    obtain ⟨value, gradient⟩ := axial_jet_continuous (square := 0) tube ⟨le_rfl, zero_lt_one⟩ label
    apply admissible_closed.mem_of_tendsto (b := 𝓝[>] (0:ℝ)) ((value.prodMk gradient).mono Ioi_subset_Ici_self)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
      with arg ha hb
    exact positive_jet tube ⟨ha, hb⟩ label hl
  · exact positive_jet tube ⟨pos, mem.2⟩ label hl

theorem immersed {data : MovingData} {param square label : ℝ} (tube : Folded.BufferedTube data param)
    (mem : square ∈ Ico (0:ℝ) 1) (hl : label ∈ labels) : deriv (fittedPoints data param square) label ≠ 0 := by
  rcases le_total 0 label with pos | neg
  · exact nonnegative_immersed tube mem ⟨pos, hl.2⟩
  let curve := fittedPoints data param square
  have positive : deriv curve (-label) ≠ 0 := nonnegative_immersed tube mem ⟨by linarith, by linarith [hl.1]⟩
  have mirrorEq : (fun arg => curve (-arg)) = FoldedOrbitGapReflection.mirror ∘ curve :=
    funext (fitted_reflect data param square)
  have diff := (label_regular tube mem label).differentiableAt (by norm_num)
  have tangent := (FoldedOrbitGapReflection.mirror.hasFDerivAt.comp_hasDerivAt label diff.hasDerivAt).deriv
  change deriv (FoldedOrbitGapReflection.mirror ∘ curve) label = _ at tangent
  rw [← mirrorEq, deriv_comp_neg] at tangent
  intro hz
  rw [hz, map_zero, neg_eq_zero] at tangent
  exact positive tangent

theorem signed {data : MovingData} {param square : ℝ} (tube : Folded.BufferedTube data param)
    (mem : square ∈ Ico (0:ℝ) 1) : FoldedMeridian.SignedSection (fittedPoints data param square) :=
  ⟨fun label _ => label_regular tube mem label, fun label _ => fitted_unit tube mem label, fitted_reflect data param square⟩

end Cartan.FittedSquareMeridians

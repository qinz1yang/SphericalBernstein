import Cartan.Lib.CartanOrbitSection

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace Cartan.PolarEvenRadialGerms

open Cartan.Round

theorem smoothRepresentative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {field : E → F} {point : E} (smooth : ∀ᶠ pos in 𝓝 point, ContDiffAt ℝ ∞ field pos) :
    ∃ globalField : E → F, ContDiff ℝ ∞ globalField ∧ globalField =ᶠ[𝓝 point] field := by
  obtain ⟨radius, positive, region⟩ := Metric.nhds_basis_closedBall.mem_iff.mp smooth
  let cutoff : ContDiffBump point := ⟨radius / 2, radius, half_pos positive, half_lt_self positive⟩
  refine ⟨fun pos => cutoff pos • field pos, contDiff_iff_contDiffAt.mpr (fun pos => ?_), ?_⟩
  · by_cases member : pos ∈ closedBall point radius
    · exact cutoff.contDiff.contDiffAt.smul (region member)
    · have outside : pos ∉ tsupport cutoff := by simpa [cutoff.tsupport_eq, cutoff] using member
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outside] with other heq
      simp [heq]
  · filter_upwards [cutoff.eventuallyEq_one] with pos heq
    change cutoff pos = 1 at heq
    simp [heq]

theorem radialPair {dim aux : ℕ} (law : Cartan.Polar.EvenRadialExtension dim)
    {field : ℝ × Space aux → ℝ × ℝ} {base : Space aux}
    (smooth : ∀ᶠ pos in 𝓝 ((0 : ℝ), base), ContDiffAt ℝ ∞ field pos)
    (even : ∀ᶠ pos in 𝓝 ((0 : ℝ), base), field (-pos.1, pos.2) = field pos) :
    ∀ᶠ pos in 𝓝 ((0 : Space dim), base),
      ContDiffAt ℝ ∞ (fun arg : Space dim × Space aux => field (‖arg.1‖, arg.2)) pos := by
  obtain ⟨globalField, hs, hg⟩ := smoothRepresentative smooth
  let mirror := fun pos : ℝ × Space aux => (-pos.1, pos.2)
  have cm : ContDiff ℝ ∞ mirror := contDiff_fst.neg.prodMk contDiff_snd
  have tm : Tendsto mirror (𝓝 ((0 : ℝ), base)) (𝓝 ((0 : ℝ), base)) := by
    simpa [ContinuousAt, mirror] using cm.continuous.continuousAt (x := ((0 : ℝ), base))
  let balanced := fun pos => (2 : ℝ)⁻¹ • (globalField pos + globalField (mirror pos))
  have hb : ContDiff ℝ ∞ balanced := (hs.add (hs.comp cm)).const_smul _
  have symm (rad : ℝ) (foot : Space aux) : balanced (-rad, foot) = balanced (rad, foot) := by
    simp [balanced, mirror, add_comm]
  have germ : balanced =ᶠ[𝓝 ((0 : ℝ), base)] field := by
    filter_upwards [hg, tm.eventually hg, even] with pos hpos hneg heven
    change globalField (mirror pos) = field (mirror pos) at hneg
    change field (mirror pos) = field pos at heven
    simp only [balanced, hpos, hneg, heven, ← two_smul ℝ, smul_smul]
    norm_num
  let project := fun arg : Space dim × Space aux => (‖arg.1‖, arg.2)
  have tend : Tendsto project (𝓝 ((0 : Space dim), base)) (𝓝 ((0 : ℝ), base)) := by
    simpa [ContinuousAt, project] using (continuous_fst.norm.prodMk continuous_snd).continuousAt
      (x := ((0 : Space dim), base))
  have first := law aux _ hb.fst (fun rad foot => congrArg Prod.fst (symm rad foot))
  have second := law aux _ hb.snd (fun rad foot => congrArg Prod.snd (symm rad foot))
  have eqNear : balanced ∘ project =ᶠ[𝓝 ((0 : Space dim), base)] field ∘ project :=
    germ.comp_tendsto tend
  filter_upwards [eqNear.eventuallyEq_nhds] with pos hpos
  exact (first.prodMk second).contDiffAt.congr_of_eventuallyEq hpos.symm

end Cartan.PolarEvenRadialGerms

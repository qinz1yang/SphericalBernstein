import Cartan.Lib.FoldedBindingCollar
import Cartan.Lib.FoldedOrbitGapForms

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Cartan.Proof.BindingPolarCurvature

open FoldedBindingCollar

abbrev wall : ℝ := Real.pi / 6

theorem wall_pos : 0 < wall := by unfold wall; positivity

variable {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]

def labelJet (field : ℝ × ℝ → Target) (pair : ℝ × ℝ) : Target :=
  fderiv ℝ field pair (0, 1)

theorem labelJet_smooth {width : ℝ} {field : ℝ × ℝ → Target}
    (smooth : SmoothStrip width field) : SmoothStrip width (labelJet field) := by
  intro radial hr label hz
  exact ((smooth radial hr label hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem hasDeriv_labelJet {field : ℝ × ℝ → Target} {radial label : ℝ}
    (smooth : DifferentiableAt ℝ field (radial, label)) :
    HasDerivAt (fun angle => field (radial, angle)) (labelJet field (radial, label)) label :=
  smooth.hasFDerivAt.comp_hasDerivAt label
    ((hasDerivAt_const label radial).prodMk (hasDerivAt_id label))

theorem gap_smooth {width : ℝ} {field : ℝ × ℝ → Vec 3} (smooth : SmoothStrip width field)
    (index : Fin 3) : SmoothStrip width (fun pair => sliceGap (field pair) index) := by
  intro radial hr label hz
  have coord (slot : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) slot).contDiff
    |>.contDiffAt.comp (radial, label) (smooth radial hr label hz)
  fin_cases index
  · exact coord 0
  · exact (coord 0).add (contDiffAt_const.mul (coord 1))
  · exact (coord 0).sub (contDiffAt_const.mul (coord 1))

theorem shrink_strip {condition : ℝ × ℝ → Prop} {upper : ℝ} (positive : 0 < upper)
    (near : ∀ label ∈ Icc 0 wall, ∀ᶠ pair in 𝓝 (0, label), condition pair) :
    ∃ width > 0, width ≤ upper ∧ ∀ radial ∈ Icc 0 width,
      ∀ label ∈ Icc 0 wall, condition (radial, label) := by
  let good := {pair | condition pair}
  have contained : ({0} : Set ℝ) ×ˢ Icc 0 wall ⊆ _root_.interior good := by
    rintro ⟨radial, label⟩ ⟨rfl, hz⟩
    exact mem_interior_iff_mem_nhds.mpr (near label hz)
  obtain ⟨radials, labels, hopen, _, hrad, hlab, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior contained
  obtain ⟨delta, hd, hball⟩ := Metric.mem_nhds_iff.mp
    (hopen.mem_nhds (singleton_subset_iff.mp hrad))
  refine ⟨min upper (delta / 2), lt_min positive (by linarith), min_le_left .., ?_⟩
  intro radial hr label hz
  have hr' : radial ∈ Metric.ball (0 : ℝ) delta := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    linarith [hr.2.trans (min_le_right upper (delta / 2))]
  exact interior_subset (hprod (show (radial, label) ∈ radials ×ˢ labels from
    ⟨hball hr', hlab hz⟩))

theorem labelJet_of_eqOn {field : ℝ × ℝ → Target} {curve : ℝ → Target}
    {value : Target} {label : ℝ} (hz : label ∈ Icc 0 wall)
    (smooth : DifferentiableAt ℝ field (0, label))
    (agree : ∀ angle ∈ Icc 0 wall, field (0, angle) = curve angle)
    (diff : HasDerivAt curve value label) : labelJet field (0, label) = value := by
  let unique := uniqueDiffOn_Icc wall_pos label hz
  exact ((hasDeriv_labelJet smooth).hasDerivWithinAt.derivWithin unique).symm.trans
    ((diff.hasDerivWithinAt.congr_of_mem agree hz).derivWithin unique)

end Cartan.Proof.BindingPolarCurvature

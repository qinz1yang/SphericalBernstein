import Cartan.Lib.FoldedMeridianControl

noncomputable section

open Set

namespace Cartan.SignedMeridianTangentControl

private def mirrorLinear : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun point := !₂[point 0, -(point 1), -(point 2)]
  map_add' first second := by ext index; fin_cases index <;> simp [add_comm]
  map_smul' scalar point := by ext index; fin_cases index <;> simp

private def mirror := LinearMap.toContinuousLinearMap mirrorLinear

private theorem mirror_norm (point : Vec 3) : ‖mirror point‖ = ‖point‖ := by
  change ‖(!₂[point 0, -(point 1), -(point 2)] : Vec 3)‖ = ‖point‖
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

private abbrev wall : ℝ := Real.pi / 6

theorem closed_control {curve : ℝ → Vec 3} (data : FoldedMeridian.SignedSection curve)
    (hlength : ∀ z ∈ Ioo 0 wall, ‖deriv curve z‖ ∈ Icc (1 / 12 : ℝ) 8)
    (hbound : ∀ z ∈ Ioo 0 wall, ‖deriv (fun arg => direction (deriv curve arg)) z‖ ≤ 48) :
    (∀ z ∈ Icc (-wall) wall, 1 / 12 ≤ ‖deriv curve z‖) ∧
    ∀ first ∈ Icc (-wall) wall, ∀ second ∈ Icc (-wall) wall,
      ‖direction (deriv curve first) - direction (deriv curve second)‖ ≤ 48 * |first - second| := by
  let tangent := fun z => direction (deriv curve z)
  have hw : 0 < wall := by unfold wall; positivity
  have hcl := closure_Ioo hw.ne
  have hsub : Icc 0 wall ⊆ Icc (-wall) wall := Icc_subset_Icc (by linarith) le_rfl
  have hvc (z : ℝ) (hz : z ∈ Icc 0 wall) : ContDiffAt ℝ 1 (deriv curve) z :=
    (data.contDiffAt z (hsub hz)).derivWithin (by norm_num)
  have hsc : ContinuousOn (fun z => ‖deriv curve z‖) (closure (Ioo 0 wall)) := by
    rw [hcl]
    exact fun z hz => (hvc z hz).continuousAt.norm.continuousWithinAt
  have hclosed : MapsTo (fun z => ‖deriv curve z‖) (Icc 0 wall) (Icc (1 / 12 : ℝ) 8) := by
    have hh : MapsTo (fun z => ‖deriv curve z‖) (Ioo 0 wall) (Icc (1 / 12 : ℝ) 8) := hlength
    simpa only [hcl, isClosed_Icc.closure_eq] using hh.closure_of_continuousOn hsc
  have hdiff (z : ℝ) (hz : z ∈ Icc 0 wall) : DifferentiableAt ℝ tangent z := by
    have hvel := (hvc z hz).differentiableAt (by norm_num)
    have hpos : 0 < ‖deriv curve z‖ := by linarith [(hclosed hz).1]
    exact ((hvel.norm ℝ (norm_pos_iff.mp hpos)).inv hpos.ne').smul hvel
  have hopen : LipschitzOnWith 48 tangent (Ioo 0 wall) :=
    (convex_Ioo 0 wall).lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz => hdiff z (Ioo_subset_Icc_self hz)) (fun z hz => hbound z hz)
  have hcont : ContinuousOn tangent (closure (Ioo 0 wall)) := by
    rw [hcl]
    exact fun z hz => (hdiff z hz).continuousAt.continuousWithinAt
  have hposlip : LipschitzOnWith 48 tangent (Icc 0 wall) := by
    simpa only [hcl] using hopen.closure hcont
  have hplus (first second : ℝ) (hf : first ∈ Icc 0 wall) (hs : second ∈ Icc 0 wall) :
      ‖tangent first - tangent second‖ ≤ 48 * |first - second| := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_ofNat] using hposlip.dist_le_mul first hf second hs
  have hmirror : (fun arg => curve (-arg)) = mirror ∘ curve := funext data.reflect
  have hvelmirror (z : ℝ) (hz : z ∈ Icc 0 wall) : deriv curve (-z) = -mirror (deriv curve z) := by
    have hdiffCurve := (data.contDiffAt z (hsub hz)).differentiableAt (by norm_num)
    have hh := (mirror.hasFDerivAt.comp_hasDerivAt z hdiffCurve.hasDerivAt).deriv
    rw [← hmirror, deriv_comp_neg] at hh
    exact neg_eq_iff_eq_neg.mp hh
  have htmirror (z : ℝ) (hz : z ∈ Icc 0 wall) : tangent (-z) = -mirror (tangent z) := by
    simp [tangent, direction, hvelmirror z hz, mirror_norm]
  have hminus (first second : ℝ) (hf : first ∈ Icc (-wall) 0) (hs : second ∈ Icc (-wall) 0) :
      ‖tangent first - tangent second‖ ≤ 48 * |first - second| := by
    have hf' : -first ∈ Icc 0 wall := ⟨by linarith [hf.2], by linarith [hf.1]⟩
    have hs' : -second ∈ Icc 0 wall := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have href (arg : ℝ) (ha : -arg ∈ Icc 0 wall) : tangent arg = -mirror (tangent (-arg)) := by
      simpa only [neg_neg] using htmirror (-arg) ha
    rw [href first hf', href second hs', neg_sub_neg, ← map_sub, mirror_norm]
    simpa only [neg_sub_neg] using hplus (-second) (-first) hs' hf'
  constructor
  · intro z hz
    rcases le_total 0 z with hpos | hneg
    · exact (hclosed ⟨hpos, hz.2⟩).1
    · have hm : -z ∈ Icc 0 wall := ⟨by linarith, by linarith [hz.1]⟩
      have hh := hvelmirror (-z) hm
      rw [neg_neg] at hh
      rw [hh, norm_neg, mirror_norm]
      exact (hclosed hm).1
  · have hcross (first second : ℝ) (hf : first ∈ Icc (-wall) 0) (hs : second ∈ Icc 0 wall) :
        ‖tangent first - tangent second‖ ≤ 48 * |first - second| := by
      calc
        _ ≤ ‖tangent first - tangent 0‖ + ‖tangent 0 - tangent second‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ 48 * |first - 0| + 48 * |0 - second| := add_le_add
          (hminus first 0 hf ⟨by linarith, le_rfl⟩) (hplus 0 second ⟨le_rfl, hw.le⟩ hs)
        _ = _ := by rw [abs_of_nonpos (by linarith [hf.2] : first - 0 ≤ 0),
                       abs_of_nonpos (by linarith [hs.1] : 0 - second ≤ 0),
                       abs_of_nonpos (by linarith [hf.2, hs.1] : first - second ≤ 0)]; ring
    intro first hf second hs
    change ‖tangent first - tangent second‖ ≤ _
    rcases le_total first 0 with hn | hp <;> rcases le_total second 0 with hn' | hp'
    · exact hminus first second ⟨hf.1, hn⟩ ⟨hs.1, hn'⟩
    · exact hcross first second ⟨hf.1, hn⟩ ⟨hp', hs.2⟩
    · rw [norm_sub_rev, abs_sub_comm]
      exact hcross second first ⟨hs.1, hn'⟩ ⟨hp, hf.2⟩
    · exact hplus first second ⟨hp, hf.2⟩ ⟨hp', hs.2⟩

end Cartan.SignedMeridianTangentControl

import Cartan.Spec.cartan_signed_short_chord_support
import Cartan.Lib.ShortMeridianFrame
import Cartan.Lib.SignedMeridianTangentControl
import Cartan.Lib.ShortMeridianProjection

open Set
open scoped InnerProductSpace

namespace Cartan.Proof

theorem cartan_signed_short_chord_support : Cartan.Spec.cartan_signed_short_chord_support := by
  intro points param logq data bounds
  let curve := points logq
  let wall := Real.pi / 6
  have hw : 0 < wall := by dsimp [wall]; positivity
  have hsub : Ioo 0 wall ⊆ Icc (-wall) wall := fun z hz => ⟨by linarith [hz.1], hz.2.le⟩
  have hlength (z : ℝ) (hz : z ∈ Ioo 0 wall) : ‖deriv curve z‖ ∈ Icc (1 / 12 : ℝ) 8 :=
    ⟨(bounds z hz).1, (bounds z hz).2.1⟩
  have hreg (z : ℝ) (hz : z ∈ Ioo 0 wall) : deriv curve z ≠ 0 :=
    norm_pos_iff.mp (by linarith [(hlength z hz).1])
  have hder (z : ℝ) (hz : z ∈ Ioo 0 wall) : ‖deriv (fun arg => direction (deriv curve arg)) z‖ ≤ 48 := by
    let slice := measureSlice points param logq z
    have hshape : slice.curv 0 ^ 2 ≤ ∑ idx, slice.curv idx ^ 2 :=
      Finset.single_le_sum (fun idx _ => sq_nonneg (slice.curv idx)) (Finset.mem_univ 0)
    have hcurv : slice.curv 0 ^ 2 ≤ 25 := hshape.trans (bounds z hz).2.2.le
    have ht := ShortMeridianFrame.tangent_bound (curve := curve) isOpen_Ioo
      (fun arg harg => data.contDiffAt arg (hsub harg)) (fun arg harg => data.norm_eq_one arg (hsub harg))
      hreg hz hcurv
    linarith only [ht, (hlength z hz).2]
  obtain ⟨hclosed, hlip⟩ := SignedMeridianTangentControl.closed_control data hlength hder
  dsimp only
  intro foot hf other ho hwidth
  let normal := direction (crossVec (curve foot) (deriv curve foot))
  change 2 * |⟪normal, curve other - curve foot⟫_ℝ| ≤ 2560 * ‖curve other - curve foot‖ ^ 2
  have hordered {lo hi : ℝ} (hinc : Icc lo hi ⊆ Icc (-wall) wall) (hfoot : foot ∈ Icc lo hi)
      (hsep : hi - lo ≤ 1 / 64) :
      2 * |⟪normal, curve hi - curve lo⟫_ℝ| ≤ 2560 * ‖curve hi - curve lo‖ ^ 2 :=
    ShortMeridianProjection.ordered_short_chord hfoot hsep normal (ShortMeridianFrame.direction_norm_le _)
      (fun z hz => (data.contDiffAt z (hinc hz)).differentiableAt (by norm_num))
      (fun z hz => hclosed z (hinc hz)) (ShortMeridianFrame.normal_orthogonal _ _)
      (fun z hz => hlip z (hinc hz) foot hf)
  rcases le_total foot other with hfo | hof
  · exact hordered (Icc_subset_Icc hf.1 ho.2) ⟨le_rfl, hfo⟩ ((le_abs_self _).trans hwidth)
  · rw [← neg_sub (curve foot) (curve other), inner_neg_right, abs_neg, norm_neg]
    exact hordered (Icc_subset_Icc ho.1 hf.2) ⟨hof, le_rfl⟩
      ((le_abs_self _).trans (by rwa [abs_sub_comm]))

end Cartan.Proof

import Cartan.Spec.angular_slope_contact_normal_variation
import Cartan.Proof.angular_slope_contact_normal_variation.Stationarity

noncomputable section

open Cartan.AngularCylinder Cartan.AngularCylinder.Contact
open scoped ContDiff RealInnerProductSpace

namespace Cartan.Proof

theorem angular_slope_contact_normal_variation : Cartan.Spec.angular_slope_contact_normal_variation := by
  intro size graph point scale curvature hp hpos hslope hbound hpen hm
  let g := grad graph.distance point
  let normal := unitNormal graph.defining point
  let parallel := unitNormal graph.distance point
  let dir := graph.surfaceGrad graph.distance point
  let omega := pairing g normal
  let Q := length g
  let P := length dir
  let c := tangent point (fderiv ℝ (grad graph.distance) point dir)
  let N := normalVariation graph.defining point dir
  let N₀ := normalVariation graph.distance point dir
  let B := scale ^ 2 * |graph.distance point|
  change length N ≤ 3 * curvature * P ∧ length (N - N₀) ≤
    2 * curvature * P ^ 2 + 2 * scale ^ 2 * |graph.distance point| * P
  suffices h : length N ≤ 3 * curvature * P ∧ length (N - N₀) ≤ 2 * curvature * P ^ 2 + 2 * B * P by
    simpa only [B, mul_assoc] using h
  change 0 < omega at hpos
  change P ≤ 1 / 4 at hslope
  change B ≤ curvature at hpen
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ curvature := hB.trans hpen
  have hP : 0 ≤ P := length_nonneg dir
  have hu : inner ℝ point.2 point.2 = 1 := by simp [hp.2.1]
  have ha := graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds hp.1)
  have hdef : grad graph.defining point ≠ 0 := by
    intro h
    simp [omega, normal, unitNormal, h] at hpos
  have hQ : 1 ≤ Q := by
    have hang := graph.angular_unit point hp.1 hp.2.1
    change ‖g.2‖ = 1 at hang
    have hh : Q ^ 2 = g.1 ^ 2 + 1 := by
      rw [length_sq, pairing, real_inner_self_eq_norm_sq, hang]
      ring
    nlinarith [length_nonneg g, sq_nonneg g.1]
  have hQpos : 0 < Q := by linarith
  have hg : g ≠ 0 := (length_eq_zero g).not.mp hQpos.ne'
  have hn := normal_pair_self hdef
  have hn₀ := normal_pair_self hg
  change pairing normal normal = 1 at hn
  change pairing parallel parallel = 1 at hn₀
  have hdir : dir = perp normal g := by
    change levelProjection graph.defining point _ = _
    have hg' : inner ℝ point.2 g.2 = 0 := by rw [real_inner_comm]; exact grad_radial_inner hu
    simp only [levelProjection, tangent_apply_fixed g hg', perp, normal, g]
  have hdecomp : g = dir + omega • normal := by rw [hdir]; unfold perp omega; abel
  have hdorth : pairing dir normal = 0 := hdir ▸ pair_perp normal g hn
  have hdr : inner ℝ point.2 dir.2 = 0 := by
    rw [hdir]
    have hg' : inner ℝ point.2 g.2 = 0 := by rw [real_inner_comm]; exact grad_radial_inner hu
    have hn' : inner ℝ point.2 normal.2 = 0 := normal_radial _ hu
    simp [perp, inner_sub_right, real_inner_smul_right, hg', hn']
  have hpyth : Q ^ 2 = P ^ 2 + omega ^ 2 := by
    rw [length_sq, length_sq]
    conv_lhs => rw [hdecomp]
    simp only [pair_add_left, pair_add_right, pair_smul_left, pair_smul_right, hdorth,
      show pairing normal dir = 0 by rwa [pair_comm], hn, mul_zero, mul_one, add_zero, zero_add]
    ring
  have hω : 3 / 4 ≤ omega := by
    have hq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hQ 2
    have hp' := pow_le_pow_left₀ hP hslope 2
    by_contra! hlt
    nlinarith [pow_le_pow_left₀ hpos.le hlt.le 2]
  have hωQ : omega ≤ Q := by
    apply le_of_pow_le_pow_left₀ two_ne_zero hQpos.le
    nlinarith [sq_nonneg P]
  have hc : length c ≤ curvature * P := by
    have hcr : inner ℝ point.2 c.2 = 0 := tangent_radial hu _
    have hh := hbound dir c
    change |pairing (fderiv ℝ (grad graph.distance) point (tangent point dir)) (tangent point c)| ≤ _ at hh
    rw [tangent_apply_fixed dir hdr, tangent_apply_fixed c hcr, ← tangent_pair _ c hcr] at hh
    change |pairing c c| ≤ curvature * P * length c at hh
    rw [← length_sq, abs_of_nonneg (sq_nonneg _)] at hh
    by_cases hz : length c = 0
    · rw [hz]; positivity
    · exact le_of_mul_le_mul_right (by simpa [pow_two] using hh) (lt_of_le_of_ne (length_nonneg c) (Ne.symm hz))
  have hN : N = omega⁻¹ • (perp normal c + (scale ^ 2 * graph.distance point) • dir) := by
    have h := graph_contact graph scale hp hdef hm
    change omega • N = _ at h
    rw [← h, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have hN₀ : N₀ = Q⁻¹ • perp parallel c := variation_formula ha hg hu dir
  have hinv : omega⁻¹ ≤ 4 / 3 := by
    rw [← one_div, div_le_iff₀ hpos]
    linarith
  have hinvQ : Q⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ hQpos]
    linarith
  have hcoef : |scale ^ 2 * graph.distance point| = B := by rw [abs_mul, abs_of_nonneg (sq_nonneg scale)]
  have hpush : length ((scale ^ 2 * graph.distance point) • dir) = B * P := by
    rw [length_smul, hcoef]
  have hΔnon : 0 ≤ omega⁻¹ - Q⁻¹ := sub_nonneg.mpr ((inv_le_inv₀ hQpos hpos).mpr hωQ)
  have hΔ : omega⁻¹ - Q⁻¹ ≤ P ^ 2 := by
    have hden : 1 ≤ omega * Q * (Q + omega) := by
      have hmul := mul_le_mul hω hQ (by norm_num : (0 : ℝ) ≤ 1) hpos.le
      have hsum : 7 / 4 ≤ Q + omega := by linarith
      have hprod := mul_le_mul hmul hsum (by norm_num : (0 : ℝ) ≤ 7 / 4)
        (mul_nonneg hpos.le hQpos.le)
      linarith
    have he : omega⁻¹ - Q⁻¹ = P ^ 2 / (omega * Q * (Q + omega)) := by
      field_simp [hpos.ne', hQpos.ne', show Q + omega ≠ 0 by positivity]
      nlinarith only [hpyth]
    rw [he, div_le_iff₀ (by linarith : 0 < omega * Q * (Q + omega))]
    exact le_mul_of_one_le_right (sq_nonneg _) hden
  have hgap : length (perp normal c - perp parallel c) ≤ (3 / 2) * P * length c := by
    have hpair : pairing normal parallel = omega / Q := by
      change pairing normal (Q⁻¹ • g) = _
      rw [pair_smul_right, pair_comm normal g, div_eq_inv_mul]
    have hgapsq := perp_gap_length normal parallel c hn hn₀
    rw [hpair] at hgapsq
    have hshape : 1 - (omega / Q) ^ 2 = (P / Q) ^ 2 := by
      field_simp [hQpos.ne']
      linarith only [hpyth]
    rw [hshape] at hgapsq
    have hdiv : P / Q ≤ P := by
      rw [div_le_iff₀ hQpos]
      exact le_mul_of_one_le_right hP hQ
    have hsquare := pow_le_pow_left₀ (div_nonneg hP hQpos.le) hdiv 2
    have hmul := mul_le_mul_of_nonneg_right hsquare (sq_nonneg (length c))
    have hh : 2 * (P ^ 2 * length c ^ 2) ≤ ((3 / 2) * P * length c) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg P) (sq_nonneg (length c))]
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hP)
      (length_nonneg c))
    linarith only [hgapsq, hmul, hh]
  constructor
  · rw [hN, length_smul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hh := length_add_le (perp normal c) ((scale ^ 2 * graph.distance point) • dir)
    rw [hpush] at hh
    have ht := (perp_length_le normal c hn).trans hc
    have hb := mul_le_mul_of_nonneg_right hpen hP
    have hle : length (perp normal c + (scale ^ 2 * graph.distance point) • dir) ≤
        2 * (curvature * P) := by linarith
    calc
      _ ≤ (4 / 3) * (2 * (curvature * P)) :=
        mul_le_mul hinv hle (length_nonneg _) (by norm_num)
      _ ≤ _ := by nlinarith [mul_nonneg hK hP]
  · have he : N - N₀ = (omega⁻¹ - Q⁻¹) • perp normal c +
        Q⁻¹ • (perp normal c - perp parallel c) +
        omega⁻¹ • ((scale ^ 2 * graph.distance point) • dir) := by
      rw [hN, hN₀]
      match_scalars <;> ring
    rw [he]
    refine (length_add_le _ _).trans ((add_le_add (length_add_le _ _) le_rfl).trans ?_)
    rw [length_smul, length_smul, length_smul, abs_of_nonneg hΔnon,
      abs_of_nonneg (inv_nonneg.mpr hQpos.le), abs_of_nonneg (inv_nonneg.mpr hpos.le), hpush]
    have hterm₁ := mul_le_mul hΔ ((perp_length_le normal c hn).trans hc) (length_nonneg _) (sq_nonneg P)
    have hterm₂ := mul_le_mul hinvQ (hgap.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
      (length_nonneg _) zero_le_one
    have hterm₃ := mul_le_mul_of_nonneg_right hinv (mul_nonneg hB hP)
    have hsmall := mul_le_mul_of_nonneg_right hslope (mul_nonneg hK (sq_nonneg P))
    nlinarith [mul_nonneg hK (sq_nonneg P), mul_nonneg hB hP]

end Cartan.Proof

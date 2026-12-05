import Cartan.Defs
import Cartan.Lib.SpectralFormIndex
import Cartan.Spec.spectral_transport_signed_comparisons

namespace Cartan.Proof

open Cartan.Spectral

/-- A negative plane for `g` is negative for any `f` with `f ≤ c * g`, `c > 0`. -/
theorem spectralTransport_hasNegativePlane_of_le {Space : Type} [AddCommGroup Space]
    [Module ℝ Space] {f g : Space → ℝ} {n : ℕ} (c : ℝ) (hc : 0 < c)
    (h : ∀ x, f x ≤ c * g x) (hg : HasNegativePlane g n) : HasNegativePlane f n := by
  obtain ⟨plane, hfin, hrank, hneg⟩ := hg
  refine ⟨plane, hfin, hrank, fun v hv hv0 => ?_⟩
  have h1 := hneg v hv hv0
  have h2 := h v
  have h3 : c * g v < 0 := mul_neg_of_pos_of_neg hc h1
  linarith

/-- An index bound for `f` transfers to any `g` with `c * f ≤ g`, `c > 0`. -/
theorem spectralTransport_indexAtMost_of_le {Space : Type} [AddCommGroup Space]
    [Module ℝ Space] {f g : Space → ℝ} {n : ℕ} (c : ℝ) (hc : 0 < c)
    (h : ∀ x, c * f x ≤ g x) (hf : IndexAtMost f n) : IndexAtMost g n := by
  intro hg
  apply hf
  obtain ⟨plane, hfin, hrank, hneg⟩ := hg
  refine ⟨plane, hfin, hrank, fun v hv hv0 => ?_⟩
  have h1 := hneg v hv hv0
  have h2 := h v
  by_contra hcon
  push_neg at hcon
  have h3 : 0 ≤ c * f v := mul_nonneg hc.le hcon
  linarith

theorem spectral_transport_signed_comparisons :
    Cartan.Spec.spectral_transport_signed_comparisons := by
  intro Space _ _ grad potential mass newMass hessian delta error shift scale count he hed hd hs
    hk hpos herr hbr
  dsimp only
  obtain ⟨hlow, hup⟩ := hbr
  have h1d : 0 < 1 - delta := by linarith
  have h1d' : 0 < 1 + delta := by linarith
  have e1 : (1 - delta) * ((1 + delta) / (1 - delta)) = 1 + delta := by
    field_simp
  have e2 : (1 + delta) * ((1 - delta) / (1 + delta)) = 1 - delta := by
    field_simp
  -- lower comparison: (1 - delta) * L ≤ shifted lower form of the Hessian
  have keyLow : ∀ x, (1 - delta) * (grad x - ((1 + delta) / (1 - delta)) * potential x
      - shift * mass x) ≤ hessian x - (delta - error) * (grad x + potential x)
      - ((1 - delta) * shift / scale) * newMass x := by
    intro x
    obtain ⟨hg, hp, hn, hnm⟩ := hpos x
    have habs := abs_le.mp (herr x)
    have hm : ((1 - delta) * shift / scale) * newMass x ≤ (1 - delta) * shift * mass x := by
      have hc : 0 ≤ (1 - delta) * shift := mul_nonneg h1d.le hs
      rw [div_mul_eq_mul_div, div_le_iff₀ hk]
      have := mul_le_mul_of_nonneg_left hnm hc
      linarith
    have expand : (1 - delta) * (grad x - ((1 + delta) / (1 - delta)) * potential x
        - shift * mass x) = (1 - delta) * grad x - (1 + delta) * potential x
        - (1 - delta) * shift * mass x := by
      linear_combination (-potential x) * e1
    rw [expand]
    nlinarith [habs.1, habs.2, hm]
  -- upper comparison: shifted upper form of the Hessian ≤ (1 + delta) * U
  have keyUp : ∀ x, hessian x + (delta - error) * (grad x + potential x)
      + ((1 + delta) * shift / scale) * newMass x ≤ (1 + delta) * (grad x
      - ((1 - delta) / (1 + delta)) * potential x + shift * mass x) := by
    intro x
    obtain ⟨hg, hp, hn, hnm⟩ := hpos x
    have habs := abs_le.mp (herr x)
    have hm : ((1 + delta) * shift / scale) * newMass x ≤ (1 + delta) * shift * mass x := by
      have hc : 0 ≤ (1 + delta) * shift := mul_nonneg h1d'.le hs
      rw [div_mul_eq_mul_div, div_le_iff₀ hk]
      have := mul_le_mul_of_nonneg_left hnm hc
      linarith
    have expand : (1 + delta) * (grad x - ((1 - delta) / (1 + delta)) * potential x
        + shift * mass x) = (1 + delta) * grad x - (1 - delta) * potential x
        + (1 + delta) * shift * mass x := by
      linear_combination (-potential x) * e2
    rw [expand]
    nlinarith [habs.1, habs.2, hm]
  -- the shifted forms bracket the Hessian
  have lowQ : ∀ x, (1 : ℝ) * (hessian x - (delta - error) * (grad x + potential x)
      - ((1 - delta) * shift / scale) * newMass x) ≤ hessian x := by
    intro x
    obtain ⟨hg, hp, hn, hnm⟩ := hpos x
    have a1 : 0 ≤ (delta - error) * (grad x + potential x) :=
      mul_nonneg (by linarith) (by linarith)
    have a2 : 0 ≤ ((1 - delta) * shift / scale) * newMass x :=
      mul_nonneg (div_nonneg (mul_nonneg h1d.le hs) hk.le) hn
    linarith
  have upQ : ∀ x, hessian x ≤ (1 : ℝ) * (hessian x + (delta - error) * (grad x + potential x)
      + ((1 + delta) * shift / scale) * newMass x) := by
    intro x
    obtain ⟨hg, hp, hn, hnm⟩ := hpos x
    have a1 : 0 ≤ (delta - error) * (grad x + potential x) :=
      mul_nonneg (by linarith) (by linarith)
    have a2 : 0 ≤ ((1 + delta) * shift / scale) * newMass x :=
      mul_nonneg (div_nonneg (mul_nonneg h1d'.le hs) hk.le) hn
    linarith
  have lowS : IndexAtMost (fun state => hessian state - (delta - error) * (grad state
      + potential state) - ((1 - delta) * shift / scale) * newMass state) count :=
    spectralTransport_indexAtMost_of_le (1 - delta) h1d keyLow hlow
  have upS : HasNegativePlane (fun state => hessian state + (delta - error) * (grad state
      + potential state) + ((1 + delta) * shift / scale) * newMass state) count :=
    spectralTransport_hasNegativePlane_of_le (1 + delta) h1d' keyUp hup
  refine ⟨⟨lowS, upS⟩, ?_, ?_⟩
  · exact spectralTransport_indexAtMost_of_le 1 one_pos lowQ lowS
  · exact spectralTransport_hasNegativePlane_of_le 1 one_pos upQ upS

end Cartan.Proof

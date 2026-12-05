import Cartan.Spec.cartan_cylinder_chamber_plane_density
import Cartan.Lib.ChamberJetApproximation
import Cartan.Lib.CylinderFormDominatedConvergence
import Cartan.Lib.NegativePlaneSequentialTransfer

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff
open Cartan.CylinderTestJets Cartan.ChamberFocalProfiles Cartan.NegativePlaneSequentialTransfer

namespace Cartan.Proof

private theorem synthesis_val {space : Submodule ℝ (Plane → ℝ)} {dim : ℕ} (basis : Fin dim → space)
    (coeff : Fin dim → ℝ) : (synthesis basis coeff).val = ∑ i, coeff i • (basis i).val := by
  simp [synthesis_apply, Submodule.coe_sum]

private theorem smooth_family_limit {moving : MovingData} {param shift : ℝ} (hp : 0 ≤ param)
    (control : MovingWindowForms.coefficientControl moving param shift) {dim : ℕ}
    (basis : Fin dim → MovingWindowForms.lipschitzTests) (seq : Fin dim → ℕ → Folded.chamberTests)
    (r b : Fin dim → ℝ) (hb : ∀ i, 0 ≤ b i) (smooth : ∀ i n, ContDiff ℝ ∞ (seq i n).val)
    (tail : ∀ i n p, r i < |p.1| → jet (seq i n).val p = 0)
    (bound : ∀ i n p, p ∈ strip → ‖jet (seq i n).val p‖ ≤ b i * angularEnvelope width p.2)
    (limit : ∀ i, ∀ᵐ p ∂stripMeasure, Tendsto (fun n => jet (seq i n).val p) atTop (𝓝 (jet (basis i).val p)))
    (idx : ℕ → ℕ) (hi : StrictMono idx) (coeff : ℕ → Fin dim → ℝ) (c : Fin dim → ℝ)
    (unit : ∀ n, ‖coeff n‖ = 1) (hc : Tendsto coeff atTop (𝓝 c)) :
    Tendsto (fun n => Folded.shiftedIntegral moving param shift
      (synthesis (fun i => seq i (idx n)) (coeff n))) atTop
      (𝓝 (3 * MovingWindowForms.lipschitzValue moving param shift (synthesis basis c))) := by
  let trial (n : ℕ) := ∑ i, coeff n i • (seq i (idx n)).val
  let base := ∑ i, c i • (basis i).val
  have htrial (n : ℕ) : ContDiff ℝ ∞ (trial n) := by
    rw [show trial n = fun x => ∑ i, coeff n i • (seq i (idx n)).val x by funext x; simp [trial]]
    exact ContDiff.sum fun i _ => (smooth i (idx n)).const_smul (coeff n i)
  have expand (n : ℕ) (p : Plane) : jet (trial n) p = ∑ i, coeff n i • jet (seq i (idx n)).val p :=
    jet_sum _ _ (fun i => ((smooth i (idx n)).differentiable (by simp)).differentiableAt)
  have hdiff (i : Fin dim) : ∀ᵐ p ∂stripMeasure, DifferentiableAt ℝ (basis i).val p := by
    obtain ⟨lip, hl⟩ := (lipschitz_properties (basis i)).1
    rw [stripMeasure_eq]
    exact ae_restrict_of_ae (hl.ae_differentiableAt (μ := volume))
  have hnorm := CylinderFormDominatedConvergence.normalized_tendsto hp control trial base htrial
    (∑ i, |r i|) (∑ i, b i) (Finset.sum_nonneg fun i _ => hb i)
  have conv : Tendsto (fun n => normalized moving param shift (trial n)) atTop
      (𝓝 (normalized moving param shift base)) := by
    apply hnorm
    · intro n p hrad; rw [expand]; apply Finset.sum_eq_zero
      intro i _
      have hr : |r i| ≤ ∑ j, |r j| := Finset.single_le_sum (fun j _ => abs_nonneg (r j)) (Finset.mem_univ i)
      rw [tail i _ _ ((le_abs_self _).trans_lt (hr.trans_lt hrad)), smul_zero]
    · intro n p hin; rw [expand, Finset.sum_mul]
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum; intro i _
      rw [norm_smul]
      have hu : ‖coeff n i‖ ≤ 1 := (norm_le_pi_norm (coeff n) i).trans_eq (unit n)
      exact (mul_le_mul hu (bound i _ _ hin) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · filter_upwards [ae_all_iff.mpr limit, ae_all_iff.mpr hdiff] with p hlim hd
      change Tendsto _ _ (𝓝 (jet (∑ i, c i • (basis i).val) p))
      simp_rw [expand, jet_sum _ _ hd]
      apply tendsto_finsetSum; intro i _
      exact (((continuous_apply i).tendsto c).comp hc).smul ((hlim i).comp hi.tendsto_atTop)
  simpa only [shifted_eq, synthesis_val, trial, base, MovingWindowForms.lipschitzValue, normalized] using
    conv.const_mul 3

theorem cartan_cylinder_chamber_plane_density : Cartan.Spec.cartan_cylinder_chamber_plane_density := by
  classical
  intro moving param shift hp control count hplane
  obtain ⟨coords, hnegative⟩ := DenseFaceTrial.map_of_plane (MovingWindowForms.lipschitzValue moving param shift) hplane
  let basis (i : Fin count) := coords (fun j => if i = j then 1 else 0)
  have family (i : Fin count) := ChamberJetApproximation.exists_approximants (basis i)
  choose seq r b hb hs ht hbound hlim using family
  apply of_sequence (value := Folded.shiftedIntegral moving param shift)
    (maps := fun n => synthesis (fun i => seq i n))
    (original := fun c => 3 * MovingWindowForms.lipschitzValue moving param shift (synthesis basis c))
  · intro scalar v
    rw [shifted_eq, shifted_eq]
    change 3 * normalized moving param shift (scalar • v.val) = _
    rw [normalized_smul]; ring
  · intro c hc
    have he : synthesis basis c = coords c := (synthesis_apply basis c).trans (LinearMap.pi_apply_eq_sum_univ coords c).symm
    rw [he]
    apply mul_neg_of_pos_of_neg (by norm_num)
    exact hnegative _ (by rintro rfl; simp at hc)
  · exact smooth_family_limit hp control basis seq r b hb hs ht hbound hlim

end Cartan.Proof

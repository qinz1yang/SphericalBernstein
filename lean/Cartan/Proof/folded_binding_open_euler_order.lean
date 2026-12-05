import Cartan.Spec.folded_binding_open_euler_order
import Cartan.Proof.folded_binding_open_euler_order.Comparison

noncomputable section

open Function Filter Topology

namespace Cartan.Proof

open BindingOpenEuler FoldedBindingBarrierComparison FoldedBindingContactGerms

theorem folded_binding_open_euler_order : Cartan.Spec.folded_binding_open_euler_order := by
  intro points param height sign amp logq label contact inside smooth reg positive
  obtain ⟨signs, _, timeInside, labelRange, touch, bound⟩ := contact
  let barrier : Field ℝ := fun _ angle => (sign * amp) * shape angle
  have barrierSmooth : ContDiffAt ℝ 2 (uncurry barrier) (logq, label) := by
    dsimp [uncurry, barrier, shape]
    fun_prop
  have casesSign : sign = -1 ∨ sign = 1 := signs
  have same : height logq label = barrier logq label := by
    rcases casesSign with neg | pos
    · simp only [barrier, neg, neg_one_mul, neg_mul] at touch ⊢
      linarith
    · simpa only [barrier, pos, one_mul] using touch
  have cosNe : Real.cos (3 * label) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [labelRange.1, Real.pi_pos],
    by linarith⟩).ne'
  have nearTime : ∀ᶠ pos : Plane in 𝓝 (logq, label), 11 < Real.exp pos.1 :=
    continuousAt_const.eventually_lt (by fun_prop : ContinuousAt (fun pos : Plane => Real.exp pos.1) (logq, label)) timeInside
  have nearLabel : ∀ᶠ pos : Plane in 𝓝 (logq, label), pos.2 ∈ Set.Ioo 0 wall :=
    continuousAt_snd.tendsto (Ioo_mem_nhds labelRange.1 inside)
  have ordered : ∀ᶠ pos : Plane in 𝓝 (logq, label), sign * height pos.1 pos.2 ≤ amp * shape pos.2 := by
    filter_upwards [nearTime, nearLabel] with pos timeOk angleOk
    exact bound pos.1 pos.2 timeOk.le ⟨angleOk.1.le, angleOk.2.le⟩
  change sign * (contactTrace points param height logq label - contactTrace points param barrier logq label) ≤ 0
  rcases casesSign with neg | pos
  · have maximum : IsLocalMax (uncurry barrier - uncurry height) (logq, label) := by
      filter_upwards [ordered] with arg comparison
      change barrier arg.1 arg.2 - height arg.1 arg.2 ≤ barrier logq label - height logq label
      rw [same, sub_self]
      simp only [barrier, neg, neg_one_mul, neg_mul] at comparison ⊢
      linarith
    have order := trace_order (site := (logq, label)) barrierSmooth smooth same.symm maximum inside cosNe
      (same ▸ reg) (same ▸ positive)
    rw [neg, neg_one_mul]
    exact neg_nonpos.mpr (sub_nonneg.mpr order)
  · have maximum : IsLocalMax (uncurry height - uncurry barrier) (logq, label) := by
      filter_upwards [ordered] with arg comparison
      change height arg.1 arg.2 - barrier arg.1 arg.2 ≤ height logq label - barrier logq label
      rw [same, sub_self]
      exact sub_nonpos.mpr (by simpa only [barrier, pos, one_mul] using comparison)
    have order := trace_order (site := (logq, label)) smooth barrierSmooth same maximum inside cosNe reg positive
    rw [pos, one_mul]
    exact sub_nonpos.mpr order

end Cartan.Proof

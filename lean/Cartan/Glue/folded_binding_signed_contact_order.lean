import Cartan.Spec.folded_binding_signed_contact_order
import Cartan.Spec.cartan_folded_smoothed_slice_buffer
import Cartan.Spec.folded_binding_divided_density_regular
import Cartan.Spec.folded_binding_slope_symbol_nonnegative
import Cartan.Spec.folded_binding_reflected_height_c2
import Cartan.Spec.folded_binding_open_euler_order
import Cartan.Spec.folded_binding_focal_euler_limit

namespace Cartan.Glue

open Filter Set Topology Folded FoldedCenterPreparation SharpContinuation
open FoldedBindingBarrierComparison FoldedBindingContactGerms

theorem folded_binding_signed_contact_order :
    Spec.cartan_folded_smoothed_slice_buffer → Spec.folded_binding_divided_density_regular →
    Spec.folded_binding_slope_symbol_nonnegative → Spec.folded_binding_reflected_height_c2 →
    Spec.folded_binding_open_euler_order → Spec.folded_binding_focal_euler_limit →
    Spec.folded_binding_signed_contact_order := by
  intro buffers densities symbols reflections interiorOrders focalLimits moving dim dimBound tube
  obtain ⟨cutoff, positive, buffered⟩ := buffers moving dim dimBound tube
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready
  let param := parameter dim
  let sectionMap := roundSection moving rows
  let points := sectionSlice sectionMap
  have caps : SmoothCapRows (fittedRows moving param) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have buffer : SectionBuffer sectionMap := buffered rows caps (fun band => (ready.1 band).2.2)
  have dimReal : (8 : ℝ) ≤ dim := by exact_mod_cast dimBound
  have paramPos : 0 < param := by
    change 0 < 3 / ((dim : ℝ) - 1)
    exact div_pos (by norm_num) (by linarith)
  change OnClosedGate dim sectionMap force _
  intro time timeMem embedding height solution jet sign amp logq label contact _ eps epsPos
  have labelMem : label ∈ Ioc 0 wall := contact.2.2.2.1
  have wallPos : 0 < wall := by dsimp [wall]; positivity
  have valid : label ∈ SharpContinuation.labels :=
    ⟨(neg_nonpos.mpr wallPos.le).trans labelMem.1.le, labelMem.2⟩
  have inside : |height logq label| < 1 / 2 ^ 18 :=
    (jet.1 logq label valid).trans_lt (by norm_num)
  have regular := densities moving param rows paramPos tube caps buffer logq label _ labelMem inside
  have symbol := symbols moving param rows paramPos tube caps buffer logq label _ labelMem inside regular
  have gap_eq (angle : ℝ) : sign * (increment dim sectionMap height logq angle -
      increment dim sectionMap (fun _ z => (sign * amp) * shape z) logq angle) =
      signedTraceGap points param height sign amp logq angle := by
    dsimp only [increment, signedTraceGap, points, param]
    ring
  by_cases interior : label < wall
  · have openLabel : label ∈ Ioo 0 wall := ⟨labelMem.1, interior⟩
    have domain : univ ×ˢ Ioo 0 wall ∈ 𝓝 (logq, label) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, openLabel⟩
    have smooth : ContDiffAt ℝ 2 (Function.uncurry height) (logq, label) :=
      (solution.smoothHeight.contDiffAt domain).of_le (by simp)
    have order := interiorOrders points param height sign amp logq label contact interior smooth regular symbol
    refine ⟨label, openLabel, by simpa using epsPos, ?_⟩
    rw [gap_eq]
    exact order.trans epsPos.le
  · have atWall : label = wall := le_antisymm labelMem.2 (le_of_not_gt interior)
    subst label
    have smooth := reflections moving dim rows force dimBound tube caps buffer time timeMem
      embedding height solution jet logq contact.2.2.1
    obtain ⟨limit, nonpos, tends⟩ := focalLimits points param height sign amp logq contact smooth regular symbol
    have near : ∀ᶠ angle in 𝓝[<] wall, angle ∈ Ioo (max 0 (wall - eps)) wall :=
      Ioo_mem_nhdsLT (max_lt wallPos (sub_lt_self _ epsPos))
    have small : ∀ᶠ angle in 𝓝[<] wall, signedTraceGap points param height sign amp logq angle < eps :=
      tends.eventually (Iio_mem_nhds (nonpos.trans_lt epsPos))
    obtain ⟨angle, ⟨left, right⟩, size⟩ := (near.and small).exists
    refine ⟨angle, ⟨(le_max_left _ _).trans_lt left, right⟩, ?_, ?_⟩
    · rw [abs_of_neg (sub_neg.mpr right)]
      linarith [(le_max_right _ _).trans_lt left]
    · rw [gap_eq]
      exact size.le

end Cartan.Glue

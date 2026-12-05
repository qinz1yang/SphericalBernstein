import Cartan.Spec.weak_trace_ball_finite_patching
import Cartan.Lib.CompactInteriorSecondJet

open Set Metric MeasureTheory Filter
open scoped Topology

namespace Cartan.Proof

theorem weak_trace_ball_finite_patching : Cartan.Spec.weak_trace_ball_finite_patching := by
  classical
  intro dim value derivative available
  let carrier := closedBall (0 : Vec dim) (3 / 2)
  have compact : IsCompact carrier := isCompact_closedBall ..
  choose radius field cap positive control represents using
    fun center : carrier => available center.val center.property
  let patch (center : carrier) := ball center.val (radius center)
  have patchOpen (center : carrier) : IsOpen (patch center) := isOpen_ball
  have overlap (left right : carrier) : EqOn (field left) (field right) (patch left ∩ patch right) := by
    have leftEq : value =ᵐ[volume.restrict (patch left ∩ patch right)] field left :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (represents left).1
    have rightEq : value =ᵐ[volume.restrict (patch left ∩ patch right)] field right :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (represents right).1
    exact Measure.eqOn_open_of_ae_eq (leftEq.symm.trans rightEq) ((patchOpen left).inter (patchOpen right))
      ((control left).regular.continuousOn.mono inter_subset_left)
      ((control right).regular.continuousOn.mono inter_subset_right)
  let glued (point : Vec dim) : ℝ :=
    if witness : ∃ center, point ∈ patch center then field witness.choose point else 0
  have agrees (center : carrier) : EqOn glued (field center) (patch center) := by
    intro point member
    have witness : ∃ index, point ∈ patch index := ⟨center, member⟩
    dsimp only [glued]
    rw [dif_pos witness]
    exact overlap witness.choose center ⟨witness.choose_spec, member⟩
  have germ (center : carrier) {point} (member : point ∈ patch center) :
      glued =ᶠ[𝓝 point] field center :=
    (agrees center).eventuallyEq_of_mem ((patchOpen center).mem_nhds member)
  have jetEq (center : carrier) (order : ℕ) {point} (member : point ∈ patch center) :
      iteratedFDeriv ℝ order glued point = iteratedFDeriv ℝ order (field center) point :=
    ((germ center member).iteratedFDeriv ℝ order).eq_of_nhds
  have covered : carrier ⊆ ⋃ center, patch center := fun point member =>
    mem_iUnion.mpr ⟨⟨point, member⟩, mem_ball_self (positive ⟨point, member⟩)⟩
  obtain ⟨chosen, covers⟩ := compact.elim_finite_subcover patch patchOpen covered
  let size := ∑ center ∈ chosen, |cap center|
  have sizeNonneg : 0 ≤ size := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bounded (order : ℕ) (allowed : order ≤ 2) (point : Vec dim) (member : point ∈ carrier) :
      ‖iteratedFDeriv ℝ order glued point‖ ≤ size := by
    obtain ⟨center, selected, inside⟩ := mem_iUnion₂.mp (covers member)
    rw [jetEq center order inside]
    exact ((control center).bounded order allowed point inside).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun index => |cap index|) (fun _ _ => abs_nonneg _) selected))
  obtain ⟨holderCap, holder⟩ := CompactInteriorSecondJet.compact_holder_of_local
    (value := iteratedFDeriv ℝ 2 glued) (exponent := 1 / 8) compact (by norm_num)
    sizeNonneg (bounded 2 le_rfl) (by
      intro point member
      let center : carrier := ⟨point, member⟩
      refine ⟨radius center, positive center, cap center, ?_⟩
      intro left leftMem right rightMem
      rw [jetEq center 2 leftMem, jetEq center 2 rightMem]
      exact (control center).holder left leftMem right rightMem)
  have inside : PhysicalSchauderAtlas.ball dim (3 / 2) ⊆ carrier := ball_subset_closedBall
  have same : ∀ᵐ point ∂volume.restrict (⋃ center ∈ chosen, patch center),
      value point = glued point ∧ derivative point = gradient glued point := by
    apply (ae_restrict_biUnion_finset_iff patch chosen _).2
    intro center _
    filter_upwards [(represents center).1, (represents center).2,
      ae_restrict_mem (μ := volume) (patchOpen center).measurableSet] with point scalar vector member
    exact ⟨scalar.trans (agrees center member).symm, vector.trans (germ center member).gradient_eq.symm⟩
  have onTarget := ae_restrict_of_ae_restrict_of_subset (inside.trans covers) same
  refine ⟨glued, max size holderCap, ⟨?_, ?_, ?_⟩, onTarget.mono (fun _ both => both.1),
    onTarget.mono (fun _ both => both.2)⟩
  · intro point member
    let center : carrier := ⟨point, inside member⟩
    have here : point ∈ patch center := mem_ball_self (positive center)
    exact (((control center).regular.contDiffAt ((patchOpen center).mem_nhds here)).congr_of_eventuallyEq
      (germ center here)).contDiffWithinAt
  · intro order allowed point member
    exact (bounded order allowed point (inside member)).trans (le_max_left ..)
  · intro left leftMem right rightMem
    exact (holder left (inside leftMem) right (inside rightMem)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (norm_nonneg _) _))

end Cartan.Proof

import Mathlib

open Set

namespace Cartan.IntervalTransportPasting

theorem transport {Source Target : Type*} [TopologicalSpace Source] [TopologicalSpace Target]
    (valid : unitInterval → (Source → Target) → Prop) {initial : Source → Target}
    (initialContinuous : Continuous initial) (initialValid : valid 0 initial)
    (localBlocks : ∀ center : unitInterval, ∃ region : Set unitInterval, IsOpen region ∧
      center ∈ region ∧ ∀ left right : unitInterval, left ≤ right → Icc left right ⊆ region →
      ∀ seed, valid left seed → ∃ family : unitInterval → Source → Target,
        Continuous (Function.uncurry family) ∧ family left = seed ∧
        ∀ time ∈ Icc left right, valid time (family time)) :
    ∃ family : unitInterval → Source → Target, Continuous (Function.uncurry family) ∧
      family 0 = initial ∧ ∀ time, valid time (family time) := by
  classical
  choose region opened contains extend using localBlocks
  obtain ⟨knot, start, mono, ⟨finish, terminal⟩, covers⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval opened
      (fun time _ => mem_iUnion.mpr ⟨time, contains time⟩)
  have through (index : ℕ) : ∃ family : unitInterval → Source → Target,
      Continuous (Function.uncurry family) ∧ family 0 = initial ∧
      ∀ time ≤ knot index, valid time (family time) := by
    induction index with
    | zero =>
      refine ⟨fun _ => initial, initialContinuous.comp continuous_snd, rfl, ?_⟩
      intro time bound
      rw [start] at bound
      have equal : time = 0 := le_antisymm bound bot_le
      simpa only [equal] using initialValid
    | succ index previous =>
      obtain ⟨old, oldContinuous, oldStart, oldValid⟩ := previous
      obtain ⟨center, subset⟩ := covers index
      obtain ⟨next, nextContinuous, agrees, nextValid⟩ := extend center _ _
        (mono (Nat.le_succ index)) subset (old (knot index)) (oldValid _ le_rfl)
      let joined := fun time : unitInterval => if time ≤ knot index then old time else next time
      refine ⟨joined, ?_, ?_, ?_⟩
      · have cont := oldContinuous.if_le nextContinuous continuous_fst (continuous_const (y := knot index))
          (fun pair equal => by
            change old pair.1 pair.2 = next pair.1 pair.2
            rw [equal, agrees])
        simpa only [joined, Function.uncurry_def, ite_apply] using cont
      · simpa [joined, show (0 : unitInterval) ≤ knot index from bot_le] using oldStart
      · intro time bound
        by_cases before : time ≤ knot index
        · simpa only [joined, ite_eq_left before] using oldValid time before
        · simpa only [joined, ite_eq_right before] using nextValid time ⟨le_of_not_ge before, bound⟩
  obtain ⟨family, cont, first, good⟩ := through finish
  exact ⟨family, cont, first, fun time => good time (by rw [terminal finish le_rfl]; exact le_top)⟩

end Cartan.IntervalTransportPasting

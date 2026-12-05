import Cartan.Lib.CartanOrbitBlocks
import Cartan.Lib.PolarSectionReordering

noncomputable section

namespace Cartan.Polar

open Cartan.Round

theorem eigenvalues_signedReflection (coord : Space 4) (index : Fin 3) :
    eigenvalues (signedReflection coord) index = -eigenvalues coord (Equiv.swap 0 2 index) := by
  have permuted : eigenvalues (reorder coord (Equiv.swap 0 2) 1) index =
      eigenvalues coord (Equiv.swap 0 2 index) :=
    congrFun (eigenvalues_reorder coord (Equiv.swap 0 2) 1) index
  rw [← permuted]
  set reversed := reorder coord (Equiv.swap 0 2) 1
  change eigenvalues (!₂[-reversed 0, -reversed 1, reversed 2, -reversed 3] : Space 4) index =
    -eigenvalues reversed index
  fin_cases index <;> simp [eigenvalues, neg_div] <;> ring

theorem chamber_signedReflection {coord : Space 4} (inside : chamber coord) :
    chamber (signedReflection coord) := by
  refine ⟨?_, ?_⟩
  · intro left right order
    simp only [eigenvalues_signedReflection, neg_le_neg_iff]
    have swapAntitone : ∀ left right : Fin 3, left ≤ right →
        Equiv.swap (0 : Fin 3) 2 right ≤ Equiv.swap 0 2 left := by decide
    exact inside.1 (swapAntitone left right order)
  · simpa [signedReflection, reorder] using inside.2

theorem sectionPoint_signedReflection (dim : ℕ) (coord : Space 4) :
    sectionPoint dim (signedReflection coord) =
      Cartan.reflection dim (sectionPoint dim (reorder coord (Equiv.swap 0 2) 1)) := by
  apply (split dim 6).injective
  have splitRefl (front : Space dim) (back : Space 6) :
      (split dim 6) (Cartan.reflection dim (join front back)) = WithLp.toLp 2 (front, -back) := by
    simp [Cartan.reflection, split_join_vectors]
  unfold sectionPoint
  rw [split_join_vectors, splitRefl]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro index
    fin_cases index <;> simp [signedReflection]

theorem sameOrbit_reflection {dim : ℕ} {point : Space (dim + 6)} {coord : Space 4}
    (orbit : SameOrbit dim point (sectionPoint dim coord)) :
    SameOrbit dim (Cartan.reflection dim point) (sectionPoint dim (signedReflection coord)) := by
  obtain ⟨rotation, orthogonal, orbit⟩ := orbit
  obtain ⟨permRotation, permOrthogonal, permOrbit⟩ :=
    sameOrbit_sectionPoint_reorder dim coord (Equiv.swap 0 2) 1 (Or.inl rfl)
  refine ⟨permRotation * rotation, permOrthogonal * orthogonal, ?_⟩
  rw [← act_act, ← reflection_act, orbit, ← reflection_act, permOrbit, sectionPoint_signedReflection]

theorem chamber_signedReflection_orbit {dim : ℕ} (point : Cartan.Sphere (dim + 5))
    (coord : Space 4) (inside : chamber coord) (orbit : SameOrbit dim point.val (sectionPoint dim coord)) :
    chamber (signedReflection coord) ∧
      SameOrbit dim (Cartan.sigma point).val (sectionPoint dim (signedReflection coord)) :=
  ⟨chamber_signedReflection inside, sameOrbit_reflection orbit⟩

end Cartan.Polar

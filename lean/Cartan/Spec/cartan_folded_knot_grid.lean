import Cartan.Defs

namespace Cartan.Spec

/-- The 513 distinct breaks of the folded knot vector increase strictly from zero to one. Every interior break lies strictly between the two closed collars. -/
def cartan_folded_knot_grid : Prop :=
  let knots := Cartan.clampedKnot 512; let collar := knots 14 / 2; knots 13 = 0 ∧ knots 525 = 1 ∧ StrictMonoOn (fun index : ℕ => knots (13 + index)) (Set.Iic 512) ∧ ∀ index : Fin 511, collar < knots (14 + index.val) ∧ knots (14 + index.val) < 1 - collar

end Cartan.Spec

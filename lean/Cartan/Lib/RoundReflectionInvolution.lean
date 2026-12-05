import Cartan.Lib.CartanOrbitSection

open Set

namespace Cartan.Polar

theorem reflection_eq_reflectVector (dim : ℕ) (vector : Cartan.Vec (dim + 6)) :
    Cartan.reflection dim vector = reflectVector dim vector := by
  apply (Cartan.split dim 6).injective
  change (Cartan.split dim 6) ((Cartan.split dim 6).symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply (WithLp.ofLp_injective 2)
  apply Prod.ext
  · ext index
    change vector (Fin.castAdd 6 index) =
      (if index.val < dim then vector (Fin.castAdd 6 index) else -vector (Fin.castAdd 6 index))
    rw [if_pos index.isLt]
  · ext index
    change -vector (Fin.natAdd dim index) =
      (if dim + index.val < dim then vector (Fin.natAdd dim index) else -vector (Fin.natAdd dim index))
    rw [if_neg (by omega)]

theorem sigma_involutive (dim : ℕ) : Function.Involutive (@Cartan.sigma dim) := by
  intro point
  apply Subtype.ext
  change Cartan.reflection dim (Cartan.reflection dim point.val) = point.val
  simp only [reflection_eq_reflectVector]
  ext index
  by_cases h : index.val < dim <;> simp [reflectVector, h]

theorem continuous_sigma (dim : ℕ) : Continuous (@Cartan.sigma dim) :=
  ((Cartan.reflection dim).continuous.comp continuous_subtype_val).subtype_mk _

end Cartan.Polar

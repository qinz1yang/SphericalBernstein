import Cartan.Lib.SignedSphericalVariation

open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.Proof.NormalEquator

theorem inner_scalar {dim : ℕ} (normal point : Vec (dim + 6))
    (hfront : (coordinates dim normal).fst = 0)
    (hmatrix : (coordinates dim normal).snd.fst = 0) :
    inner ℝ normal point = (coordinates dim point).snd.snd * (coordinates dim normal).snd.snd := by
  let tail := fun vec : Vec (dim + 6) => ((split dim 6) vec).snd
  change ((split dim 6) normal).fst = 0 at hfront
  have hmiddle : ((split 5 1) (tail normal)).fst = 0 := by
    apply frame.injective
    rw [map_zero]
    exact hmatrix
  rw [← (split dim 6).inner_map_map normal point]
  change inner ℝ ((split dim 6) normal).fst ((split dim 6) point).fst +
    inner ℝ (tail normal) (tail point) = _
  rw [hfront, inner_zero_left, zero_add, ← (split 5 1).inner_map_map (tail normal) (tail point)]
  change inner ℝ ((split 5 1) (tail normal)).fst ((split 5 1) (tail point)).fst +
    inner ℝ ((split 5 1) (tail normal)).snd ((split 5 1) (tail point)).snd = _
  rw [hmiddle, inner_zero_left, zero_add, ← lastCoord.inner_map_map]
  rfl

end Cartan.Proof.NormalEquator

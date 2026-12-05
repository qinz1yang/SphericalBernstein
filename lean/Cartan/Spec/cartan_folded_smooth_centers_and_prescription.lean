import Cartan.Defs
import Cartan.Lib.FoldedBufferedTube
import Cartan.Lib.FoldedSmoothCenters

namespace Cartan.Spec

/-- At each physical parameter Lemma 12 smooths the actual folded rows in six derivatives, fixing both caps. Their dilated orbit images are embedded signed standard spheres carrying a smooth signed ambient force with the exact center trace and arbitrarily small error in the frozen volume density and its first derivatives. -/
def cartan_folded_smooth_centers_and_prescription : Prop :=
  ∀ (moving : Cartan.MovingData) (k : ℕ), 8 ≤ k → Cartan.Folded.BufferedTube moving (3 / ((k : ℝ) - 1)) → Cartan.Folded.smoothCenters moving k

end Cartan.Spec

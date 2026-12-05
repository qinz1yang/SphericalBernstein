import Cartan.Defs
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- A smooth function even in its scalar radial variable remains jointly smooth when that variable is replaced by the norm of a k-dimensional axial vector. -/
def cartan_even_radial_extension : Prop :=
  ∀ (k : ℕ), 1 ≤ k → Cartan.Polar.EvenRadialExtension k

end Cartan.Spec

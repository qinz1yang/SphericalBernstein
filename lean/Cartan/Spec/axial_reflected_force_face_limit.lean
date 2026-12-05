import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- On a reflected double the interior force extends continuously to the face with value H + (2 + d) B(e,e) at scale d. -/
def axial_reflected_force_face_limit : Prop :=
  ∀ (surface : Set (Cartan.Sphere 6)) normal, Cartan.Axial.Reflected surface normal → ∀ scale : ℝ, scale ∈ Set.Icc 0 1 → Cartan.Axial.faceLimit scale surface normal

end Cartan.Spec

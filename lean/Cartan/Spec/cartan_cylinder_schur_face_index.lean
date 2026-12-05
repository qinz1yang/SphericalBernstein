import Cartan.Defs
import Cartan.Lib.MovingWindowForms

namespace Cartan.Spec

/-- Under the certified adjusted-cell face bounds, the sum of the adjusted cell energies has no strictly negative three-plane on smooth chamber tests. -/
def cartan_cylinder_schur_face_index : Prop :=
  ∀ (moving : Cartan.MovingData) (param ref upper : ℝ) (flux : Cartan.Flux), 0 ≤ param → 0 ≤ ref → Cartan.MovingWindowForms.coefficientControl moving param (-1/256) → Cartan.lowerFaces Cartan.Mesh.cylinder (Cartan.cylinderCellForm moving param ref upper (-1/256) flux true) → Cartan.Spectral.IndexAtMost (Cartan.MovingWindowForms.adjustedValue moving param ref upper flux) 2

end Cartan.Spec

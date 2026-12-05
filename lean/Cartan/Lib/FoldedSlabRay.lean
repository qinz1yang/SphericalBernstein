import Cartan.Lib.FoldedCoreSlabModel

noncomputable section

namespace Cartan.FoldedSlabRay

def meridian (rotation : FoldedBindingDisk.Rotation) (sample : Vec 3) : Vec 6 :=
  let matrix := FoldedBindingDisk.rotatedMatrix rotation (sample 0) (sample 1)
  WithLp.toLp 2 (Fin.snoc matrix.ofLp (sample 2))

def heightGradient {size : ℕ} (graph : AngularCylinder.LevelGraph size)
    (point : AngularCylinder.Point size) : AngularCylinder.Point size :=
  AngularCylinder.grad (fun sample => graph.distance sample - graph.defining sample) point

end Cartan.FoldedSlabRay

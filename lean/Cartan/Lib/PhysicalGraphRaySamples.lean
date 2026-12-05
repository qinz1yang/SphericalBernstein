import Cartan.Lib.PhysicalTubeTransfer

noncomputable section

open Set Cartan.PhysicalTubeTransfer

namespace Cartan.PhysicalGraphRaySamples

def AngleSamples {dim : ℕ} (center : PhysicalCenter) (height : Sphere (dim + 4) → ℝ) : Prop :=
  ∀ beta ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
    ∀ rotation (axis : Vec dim), ‖axis‖ = 1 → ∀ foot : Sphere (dim + 4),
      foot.val = PhysicalSignedTube.sourceSample rotation axis beta label →
      height foot = physicalAngle center beta label

def sectionRay (center : PhysicalCenter) (beta label : ℝ) : Vec 4 :=
  let framePair := physicalFrame center beta label
  Round.normalDirection framePair.1 framePair.2 (physicalAngle center beta label)

def rayAlong {dim : ℕ} (base : Parametrization dim) (baseNormal : AmbientField dim)
    (height : Sphere (dim + 4) → ℝ) (foot : Sphere (dim + 4)) : Vec (dim + 6) :=
  Round.normalDirection (base foot).val (baseNormal (base foot).val) (height foot)

end Cartan.PhysicalGraphRaySamples

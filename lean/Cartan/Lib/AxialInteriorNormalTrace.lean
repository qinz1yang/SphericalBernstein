import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Axial

def InteriorLiftNormalTrace (dim : ℕ) (surface : Set (Cartan.Sphere 6))
    (normal : Cartan.Round.Space 7 → Cartan.Round.Space 7) : Prop :=
  let scale := parameter dim
  ∀ point ∈ positivePart surface, ∀ direction : Cartan.Round.Space dim, ‖direction‖ = 1 →
    ∀ patch : Cartan.Round.Patch 5 7, patch.At (Cartan.Round.inSpace surface) point →
    ∀ target : Cartan.Round.Patch (dim + 4) (dim + 6),
      target.At (Cartan.Round.inSpace (lift dim surface)) (liftPoint scale point direction) →
      let liftedNormal := liftNormal scale (normal point) direction
      Cartan.Round.NormalAt target liftedNormal ∧
        Cartan.Round.mean target.chart target.base liftedNormal =
          dilationLength scale (Cartan.Round.axial point) * forceAt scale patch (normal point) /
            normalLength scale (Cartan.Round.axial (normal point))

end Cartan.Axial

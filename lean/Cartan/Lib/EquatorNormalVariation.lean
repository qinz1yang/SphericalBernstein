import Cartan.Lib.SignedSphericalVariation

noncomputable section

namespace Cartan.Polar

def equatorUnitNormal (dim : ℕ) (_point : Cartan.Vec (dim + 6)) : Cartan.Vec (dim + 6) :=
  Cartan.Round.axis (Fin.last (dim + 5))

def equatorHeightSpeed {amb : ℕ} (height : ℝ × Cartan.Vec amb → ℝ) (point : Cartan.Vec amb) : ℝ :=
  deriv (fun time => height (time, point)) 0

def SignedEquatorTest (dim : ℕ) (speed : Cartan.Vec (dim + 6) → ℝ) : Prop :=
  let base := Cartan.Round.inSpace (equator dim)
  Cartan.Round.SmoothAlong (dim + 4) base speed ∧
    (∃ support : Set (Cartan.Vec (dim + 6)), IsCompact support ∧
      support ⊆ base ∩ regularBand dim ∧ ∀ point ∈ base \ support, speed point = 0) ∧
    (∀ rotation orthogonal, ∀ point ∈ base, speed (Cartan.act rotation orthogonal point) = speed point) ∧
    ∀ point ∈ base, speed (Cartan.reflection dim point) = -speed point

end Cartan.Polar

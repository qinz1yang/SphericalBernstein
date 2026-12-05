import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedGateImages

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.FoldedGateNormalChart

structure SignedHypersurface (dim : ℕ) (surface : Set (Sphere (dim + 5)))
    (normal : Vec (dim + 6) → Vec (dim + 6)) : Prop where
  closed : Round.ClosedSurface (dim + 4) surface
  connected : IsConnected surface
  invariantImage : invariant surface
  reflectedImage : sigma '' surface = surface
  unit : Round.UnitNormal (dim + 4) (Round.inSpace surface) normal
  rotated : ∀ rotation orthogonal point, point ∈ Round.inSpace surface →
    normal (act rotation orthogonal point) = act rotation orthogonal (normal point)
  reflected : ∀ point ∈ Round.inSpace surface,
    normal (reflection dim point) = -reflection dim (normal point)

def MeridianAlignment (dim : ℕ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (normal : Vec (dim + 6) → Vec (dim + 6)) : Prop :=
  let graph := Folded.physicalAngularGraph (SharpContinuation.parameter dim) sectionMap height
  ∀ beta label, interior beta label → ∀ axis : Vec dim, ‖axis‖ = 1 →
    normal (Folded.meridianPoint axis (graph beta label)) =
      Folded.meridianPoint axis (compactNormal graph beta label)

def SignedOn (dim : ℕ) (surface : Set (Sphere (dim + 5))) (field : Vec (dim + 6) → ℝ) : Prop :=
  (∀ rotation orthogonal point, point ∈ Round.inSpace surface →
    field (act rotation orthogonal point) = field point) ∧
  ∀ point ∈ Round.inSpace surface, field (reflection dim point) = -field point

def SignedEquation (dim : ℕ) (surface : Set (Sphere (dim + 5)))
    (normal : Vec (dim + 6) → Vec (dim + 6)) (force : Vec (dim + 6) → ℝ)
    (time : unitInterval) (offset : Vec (dim + 6) → ℝ) : Prop :=
  SignedOn dim surface offset ∧ ∀ point (patch : Round.Patch (dim + 4) (dim + 6)),
    patch.At (Round.inSpace surface) point →
    Round.graphTrace patch.chart (normal ∘ patch.chart) (offset ∘ patch.chart) patch.base =
      (1 - (time : ℝ)) * force (Round.normalPoint point (normal point) (offset point))

def JacobiKernelZero (dim : ℕ) (surface : Set (Sphere (dim + 5)))
    (normal : Vec (dim + 6) → Vec (dim + 6)) (force : Vec (dim + 6) → ℝ)
    (time : unitInterval) : Prop :=
  ∀ speed : Vec (dim + 6) → ℝ, Round.SmoothAlong (dim + 4) (Round.inSpace surface) speed →
    SignedOn dim surface speed → (∀ point (patch : Round.Patch (dim + 4) (dim + 6)),
      patch.At (Round.inSpace surface) point →
      Round.jacobi patch.chart patch.base (normal point) (speed ∘ patch.chart) =
        (1 - (time : ℝ)) * (fderiv ℝ force point) (speed point • normal point)) →
    ∀ point ∈ Round.inSpace surface, speed point = 0

def SmallJet (dim : ℕ) (surface : Set (Sphere (dim + 5))) (order : ℕ) (radius : ℝ)
    (offset : Vec (dim + 6) → ℝ) : Prop :=
  ∀ degree ≤ order, ∀ point ∈ Round.inSpace surface, ‖iteratedFDeriv ℝ degree offset point‖ < radius

theorem SmallJet.mono {dim : ℕ} {surface : Set (Sphere (dim + 5))} {order smaller : ℕ}
    {radius larger : ℝ} {offset} (bound : SmallJet dim surface order radius offset)
    (degrees : smaller ≤ order) (radii : radius ≤ larger) : SmallJet dim surface smaller larger offset :=
  fun degree allowed point member => (bound degree (allowed.trans degrees) point member).trans_le radii

end Cartan.FoldedGateNormalChart

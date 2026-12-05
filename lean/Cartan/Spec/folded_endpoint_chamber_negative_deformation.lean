import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- A negative chamber test survives the endpoint Hessian perturbation. Its odd angular displacement realizes a smooth signed physical deformation supported in the regular band, with strictly negative second derivative of Hausdorff area. -/
def folded_endpoint_chamber_negative_deformation : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.HessianBounds param sectionMap → ∀ map height, Cartan.SharpContinuation.Solution dim sectionMap force 1 map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → Cartan.Polar.NegativeSignedVariation (Set.range map))

end Cartan.Spec

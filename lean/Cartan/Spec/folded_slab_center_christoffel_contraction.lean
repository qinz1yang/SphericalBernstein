import Cartan.Defs
import Cartan.Lib.FoldedSlabCenterJet

namespace Cartan.Spec

/-- Given the inverse offset row and the lowered metric entries, contracting the negative offset Christoffel matrix on the lifted vector gives the negative normal acceleration, including the time-rate correction. -/
def folded_slab_center_christoffel_contraction : Prop :=
  ∀ (points : Cartan.Field (Cartan.Vec 3)) (param logq label : ℝ), 0 < param → Cartan.FoldedContactGram.Frame points param logq label → let coord := Cartan.BindingCayleyColumns.center logq label 0; let metric := Cartan.tubeMetric points param; (metric coord)⁻¹ 2 = Cartan.FoldedSlabCenterJet.offsetRow points param logq label → Cartan.FoldedSlabCenterJet.restrictedFirstKind metric coord = Cartan.FoldedSlabCenterJet.meridianFirstKind points param logq label → ∀ time meridian : ℝ, Cartan.quadratic (Matrix.of fun first second => -(Cartan.christoffel metric coord 2 first second)) (Cartan.FoldedSlabCenterJet.lift points param logq label time meridian) = -(Cartan.FoldedSlabCenterJet.normalAcceleration points param logq label time meridian)

end Cartan.Spec

import Cartan.Spec.chord_gaussian_diagonal_mass
import Cartan.Lib.ChordGaussianSurfaceLimit

namespace Cartan.Proof

theorem chord_gaussian_diagonal_mass : Cartan.Spec.chord_gaussian_diagonal_mass := by
  intro amb half surface energy trace _ charts continuousEnergy nonnegative anchor member
  constructor
  · apply ChordGaussianSurfaceLimit.diagonal charts (continuousEnergy.add continuousOn_const) _ member
    exact fun point hp => add_nonneg (nonnegative point hp) (sq_nonneg trace)
  · exact fun scale hs => (ChordGaussianSurfaceMass.positive_scale_bounds charts continuousEnergy
      nonnegative anchor trace hs).1
  · exact fun scale hs => (ChordGaussianSurfaceMass.positive_scale_bounds charts continuousEnergy
      nonnegative anchor trace hs).2

end Cartan.Proof

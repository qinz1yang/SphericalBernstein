import Cartan.Spec.squared_integral_sampling_and_ellipse_error
import Cartan.Lib.AxialDensitySampling
import Cartan.Lib.AxialEllipseApproximation

namespace Cartan.Proof

theorem squared_integral_sampling_and_ellipse_error :
    Cartan.Spec.squared_integral_sampling_and_ellipse_error := by
  intro sampling
  refine ⟨Cartan.AxialSampling.density_sampling sampling, ?_⟩
  intro realSpace complexSpace _ _ _ _ _ _ _ projection extension degree radius bound hproj ellipse
  exact Cartan.AxialSampling.ellipse_approximation realSpace projection extension degree radius bound
    hproj ellipse

end Cartan.Proof

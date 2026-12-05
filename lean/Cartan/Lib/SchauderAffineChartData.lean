import Cartan.Defs

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.SchauderAffineChartData

structure CenteredGraph (dim amb : ℕ) (carrier : Set (Vec amb)) (origin : Vec amb) where
  chart : Vec dim → Vec amb
  project : Vec amb →L[ℝ] Vec dim
  region : Set (Vec amb)
  openRegion : IsOpen region
  image : chart '' ball 0 3 = carrier ∩ region
  regular : ContDiffOn ℝ 4 chart (ball 0 3)
  chart_zero : chart 0 = origin
  leftInverse : ∀ coord ∈ ball 0 3, project (chart coord - origin) = coord

end Cartan.SchauderAffineChartData

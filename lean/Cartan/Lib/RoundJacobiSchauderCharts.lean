import Cartan.Lib.SignedNormalHolderChart

namespace Cartan.RoundJacobiSchauderCharts

abbrev ball (dim : ℕ) (radius : ℝ) := Metric.ball (0 : Vec dim) radius

structure GraphAtlas (dim : ℕ) (surface : Set (Sphere (dim + 5))) where
  count : ℕ
  chart : Fin count → Vec (dim + 4) → Vec (dim + 6)
  param : ∀ index, Round.ParametrizesOn (Round.inSpace surface) (chart index) (ball (dim + 4) 3)
  origin : Fin count → Vec (dim + 6)
  project : Fin count → Vec (dim + 6) →L[ℝ] Vec (dim + 4)
  leftInverse : ∀ index coordinate, coordinate ∈ ball (dim + 4) 3 →
    project index (chart index coordinate - origin index) = coordinate
  cover : ∀ point ∈ Round.inSpace surface, ∃ index, point ∈ chart index '' ball (dim + 4) 1

noncomputable def principalRhs {dim : ℕ} (drift : Vec dim → Vec dim →L[ℝ] ℝ)
    (potential load sol : Vec dim → ℝ) (point : Vec dim) : ℝ :=
  load point - drift point (gradient sol point) - potential point * sol point

end Cartan.RoundJacobiSchauderCharts

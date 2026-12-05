import Cartan.Lib.FoldedSquareTubeStability

noncomputable section

namespace Cartan.FoldedLiftChords

abbrev chamber : Set (ℝ × ℝ) :=
  (Set.Ioc (0 : ℝ) (Real.pi / 2)).prod FoldedSquareTube.labels

def LowerChordWithinAt {source target : Type*} [PseudoMetricSpace source] [PseudoMetricSpace target]
    (mapping : source → target) (domain : Set source) (point : source) : Prop :=
  ∃ bound > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ other ∈ domain, dist other point < radius →
    dist other point ≤ bound * dist (mapping other) (mapping point)

def OrbitScaleAt (physical : Field (Vec 4)) (site : ℝ × ℝ) : Prop :=
  ∃ lower > (0 : ℝ), lower * Real.cos site.1 ≤ physical site.1 site.2 2 ∧
    ∀ index : Fin 3, lower * (Real.sin site.1 * FoldedSquareTube.sourceGap site.2 index) ≤
      gap (fun slot => physical site.1 site.2 slot) index

end Cartan.FoldedLiftChords

import Cartan.Defs
import Cartan.Lib.FoldedTubeVolumeJets

namespace Cartan.Spec

/-- Equality of the time and label slice germs transfers a Jacobian slope bound, including the metric in which the differential is measured. -/
def folded_ratio_slope_of_slice_germs : Prop :=
  ∀ (param : ℝ) (actual reference : Cartan.Field (Cartan.Vec 4)) (times : Set ℝ) (bound : ℝ), (∀ time ∈ times, ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), Filter.EventuallyEq (nhds (time, label)) (Function.uncurry (Cartan.Folded.sectionSlice actual)) (Function.uncurry (Cartan.Folded.sectionSlice reference))) → Cartan.FoldedTubeVolumeJets.RatioSlopeOn param reference times bound → Cartan.FoldedTubeVolumeJets.RatioSlopeOn param actual times bound

end Cartan.Spec

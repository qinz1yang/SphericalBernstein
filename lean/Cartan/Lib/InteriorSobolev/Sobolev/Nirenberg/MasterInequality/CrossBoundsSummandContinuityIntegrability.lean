import Mathlib
import Cartan.Lib.InteriorSobolev.Sobolev.Nirenberg.TestFunction.Basic
import Cartan.Lib.InteriorSobolev.Sobolev.Nirenberg.TestFunction.Defs
import Cartan.Lib.InteriorSobolev.Sobolev.Tools.DifferenceQuotient
import Cartan.Lib.InteriorSobolev.Sobolev.Tools.DifferenceQuotient.SmoothRegularity

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open Cartan.TraceRegularity.Analysis.Sobolev
open Cartan.TraceRegularity.Analysis.Sobolev.NirenbergTestFunction
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace Cartan.TraceRegularity.Analysis.Sobolev.NirenbergCrossBounds

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
lemma continuous_diffQuot_smooth
    {v : E → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    Continuous (diffQuot k h v) :=
  (contDiff_diffQuot_of_contDiff (d := d) hv k hh).continuous

omit [NeZero d] in
lemma nirenbergTestFunction_tsupport_subset_of_thickening
    {u : E → ℝ}
    {η : E → ℝ}
    {Ω' : Set E}
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) {h : ℝ} (hh_le : |h| ≤ R₀) :
    tsupport (Cartan.TraceRegularity.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
      k h η u) ⊆ Ω' :=
  (Cartan.TraceRegularity.Analysis.Sobolev.NirenbergTestFunction.tsupport_nirenbergTestFunction_subset
    (d := d) η u k h).trans (hh_support_in_Ω' hh_le)

end Cartan.TraceRegularity.Analysis.Sobolev.NirenbergCrossBounds

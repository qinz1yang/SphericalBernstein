import Cartan.Lib.PhysicalDistanceBochnerForms
import Cartan.Lib.PhysicalShortGraphSymmetry
import Cartan.Lib.PhysicalDistanceMassForms
import Cartan.Proof.physical_open_tube_signed_line
import Cartan.Proof.short_graph_variation_signed_projection

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Cartan.PhysicalGraphVariationProjection

open PhysicalDistanceHomotopy PhysicalChordGauge PhysicalSchauderVariation

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)} {height : Height dim}

theorem graph_mass (dims : 2 * halfDim dim = dim + 4) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (field : Height dim) : (areaMeasure (halfDim dim) (graphSet dim center normal field)).real univ =
      (area (Round.graph (PhysicalSignedTube.surface dim center) normal field)).toReal /
        (PatchHausdorffArea.normalization (dim + 4) : ℝ) := by
  rw [Measure.real, areaMeasure, dims, Measure.smul_apply, Measure.restrict_apply_univ, ENNReal.toReal_smul,
    SchauderShortGraphMass.graph_area_image tube, graphSet, PhysicalShortGraphSymmetry.graph_vectors tube]
  simp [NNReal.smul_def, div_eq_inv_mul, SchauderShortGraphMass.displaced]
  exact Or.inl rfl

theorem full_rate_of_signed (dims : 2 * halfDim dim = dim + 4) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (facts : GraphFacts dim center normal height) {field test : Height dim} (signed : SignedC2 dim center field)
    (short : inTube dim center field) (probe : SignedC2 dim center test) :
    fullFirstArea dim center normal field test = firstArea dim center field test := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Proof.physical_open_tube_signed_line dim center normal tube field test signed short probe]
    with step good
  exact (graph_mass dims tube _).symm.trans (facts.areaFormula _ good.1 good.2)

theorem full_equation (small : dim = 4 ∨ dim = 6) (tube : PhysicalSignedTube.SignedTube dim center normal)
    {time : ℝ} (solves : Solves dim center time height) (gated : Gate dim center height (1 / 2000))
    (facts : GraphFacts dim center normal height) {test : Height dim} (regular : ContDiff ℝ 2 test) :
    fullFirstArea dim center normal height test = (1 - time) * fullFirstArea dim center normal 0 test := by
  have dims : 2 * halfDim dim = dim + 4 := by rcases small with rfl | rfl <;> decide
  have short : inTube dim center height := by intro base member; linarith [gated.1 base member]
  have shortZero : inTube dim center 0 := by intro base _; norm_num
  have signedZero : SignedC2 dim center 0 := (PhysicalDistanceMassForms.signedHeights dim center).zero_mem
  obtain ⟨probe, signed, projects⟩ := Proof.short_graph_variation_signed_projection dim center normal tube test regular
  rw [projects height solves.1 short, projects 0 signedZero shortZero,
    full_rate_of_signed dims tube facts solves.1 short signed, full_rate_of_signed dims tube facts signedZero shortZero signed]
  exact (solves.2 probe signed).deriv

end Cartan.PhysicalGraphVariationProjection

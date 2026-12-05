import Cartan.Spec.physical_bochner_tube_coordinate_energy

namespace Cartan.Proof

theorem physical_bochner_tube_coordinate_energy : Cartan.Spec.physical_bochner_tube_coordinate_energy := by
  intro dim center normal height distance _tube gate coord point member
  let surface := Round.inSpace (PhysicalSignedTube.surface dim center)
  let graphMap (base : Vec (dim + 6)) := Round.normalPoint base (normal base) (height base)
  let foot := Function.invFunOn graphMap surface point
  have preimage : ∃ base ∈ surface, graphMap base = point := by
    obtain ⟨spherePoint, belongs, rfl⟩ := member
    exact belongs
  have footFacts : foot ∈ surface ∧ graphMap foot = point := Function.invFunOn_pos preimage
  have short : |height foot| < 1 / 4096 := by
    linarith only [gate.1 foot footFacts.1]
  obtain ⟨value, slope⟩ := coord.2 foot footFacts.1 (height foot) short
  change distance (graphMap foot) = height foot at value
  change gradient distance (graphMap foot) = Round.normalDirection foot (normal foot) (height foot) at slope
  rw [footFacts.2] at value slope
  simp only [PhysicalChordGauge.energy, PhysicalDistanceBochnerForms.gaugeEnergy,
    PhysicalDistanceBochnerForms.tangentialGradient, value, slope]
  rfl

end Cartan.Proof

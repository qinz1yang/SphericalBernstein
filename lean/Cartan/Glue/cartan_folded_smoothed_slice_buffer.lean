import Cartan.Spec.cartan_folded_smoothed_slice_buffer
import Cartan.Spec.folded_square_radial_stability
import Cartan.Spec.folded_square_reference_chart
import Cartan.Spec.folded_square_parallel_chord
import Cartan.Spec.folded_square_parallel_gaps
import Cartan.Spec.folded_square_parallel_perturbation
import Cartan.Spec.folded_square_buffer_transfer

namespace Cartan.Glue

theorem cartan_folded_smoothed_slice_buffer :
    Cartan.Spec.folded_square_radial_stability →
    Cartan.Spec.folded_square_reference_chart →
    Cartan.Spec.folded_square_parallel_chord →
    Cartan.Spec.folded_square_parallel_gaps →
    Cartan.Spec.folded_square_parallel_perturbation →
    Cartan.Spec.folded_square_buffer_transfer →
    Cartan.Spec.cartan_folded_smoothed_slice_buffer := by
  intro radialStability referenceChart parallelChord parallelGaps perturbation transfer data dim _ param tube
  obtain ⟨fittedRadial, radialBound, radialPos, radial⟩ := radialStability data param tube
  have chart := referenceChart data param tube fittedRadial
  obtain ⟨chord, chordPos, chords⟩ := parallelChord data param tube chart
  obtain ⟨gap, gapPos, gaps⟩ := parallelGaps data param tube chart
  obtain ⟨tolerance, tolerancePos, buffer⟩ := transfer _ chord gap chordPos gapPos chords gaps
  obtain ⟨stripBound, stripPos, strips⟩ := perturbation data param tube fittedRadial chart tolerance tolerancePos
  refine ⟨min radialBound stripBound, lt_min radialPos stripPos, ?_⟩
  intro rows caps close
  have radialClose : Cartan.FoldedCenterPreparation.SixJetClose (Cartan.Folded.fittedRows data param) rows radialBound :=
    fun band order horder value hvalue => (close band order horder value hvalue).trans_le (min_le_left _ _)
  have stripClose : Cartan.FoldedCenterPreparation.SixJetClose (Cartan.Folded.fittedRows data param) rows stripBound :=
    fun band order horder value hvalue => (close band order horder value hvalue).trans_le (min_le_right _ _)
  have rowRadial := radial rows caps radialClose
  exact buffer _ rowRadial (strips rows caps stripClose rowRadial)

end Cartan.Glue

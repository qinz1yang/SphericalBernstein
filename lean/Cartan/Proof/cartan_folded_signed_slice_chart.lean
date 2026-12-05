import Cartan.Spec.cartan_folded_signed_slice_chart
import Cartan.Lib.FoldedSliceInverseRegularity
import Cartan.Lib.FoldedSliceCurveRegularity

namespace Cartan.Proof

theorem cartan_folded_signed_slice_chart : Cartan.Spec.cartan_folded_signed_slice_chart := by
  intro moving param chart hp logq
  exact ⟨fun label _ => FoldedSlice.angularSlice_contDiffAt_of_source moving chart hp logq label
      (FoldedSlice.sourceBeta_contDiffAt moving chart hp logq label),
    fun label _ => FoldedSlice.angularSlice_unit moving chart hp logq label,
    FoldedSlice.angularSlice_neg moving param logq⟩

end Cartan.Proof

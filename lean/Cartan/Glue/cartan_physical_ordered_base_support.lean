import Cartan.Spec.cartan_physical_ordered_base_support
import Cartan.Spec.cartan_physical_base_short_chord_support
import Cartan.Spec.cartan_physical_ordered_positive_anchor_support
import Cartan.Spec.cartan_physical_ordered_signed_anchor_transfer

namespace Cartan.Glue

theorem cartan_physical_ordered_base_support :
    Cartan.Spec.cartan_physical_base_short_chord_support →
    Cartan.Spec.cartan_physical_ordered_positive_anchor_support →
    Cartan.Spec.cartan_physical_ordered_signed_anchor_transfer →
    Cartan.Spec.cartan_physical_ordered_base_support := by
  intro shortSupport positiveAnchor signedTransfer dim center base baseNormal hdim hbounds hchord hframe
  exact signedTransfer center
    (positiveAnchor dim center hdim hbounds hchord
      (shortSupport dim center base baseNormal hdim hbounds hframe))

end Cartan.Glue

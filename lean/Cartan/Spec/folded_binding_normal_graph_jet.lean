import Cartan.Defs
import Cartan.Lib.FoldedBindingDisk

namespace Cartan.Spec

/-- On the common collar the corrected disk represents the cosine-sine linear combination of the two meridian fields. A smooth angle with zero value and differential at the origin preserves the equatorial jet of the ray disk. -/
def folded_binding_normal_graph_jet : Prop :=
  ∀ (ray normal : Cartan.Field (Cartan.Vec 4)) (phase : Cartan.Field ℝ) (rayDisk normalDisk : Cartan.Vec 5 → Cartan.FoldedBindingDisk.Blocks) (angle : Cartan.Vec 5 → ℝ), Cartan.FoldedBindingDisk.EquatorialJet rayDisk → Cartan.FoldedBindingDisk.Agrees rayDisk (Cartan.FoldedBindingDisk.sectionSample ray) → ContDiffAt ℝ Cartan.Round.smoothOrder normalDisk 0 → Cartan.FoldedBindingDisk.Agrees normalDisk (Cartan.FoldedBindingDisk.sectionSample normal) → ContDiffAt ℝ Cartan.Round.smoothOrder angle 0 → angle 0 = 0 → fderiv ℝ angle 0 = 0 → Cartan.FoldedBindingDisk.Agrees angle (fun beta label _ => phase beta label) → let center := fun matrix => Real.cos (angle matrix) • rayDisk matrix + Real.sin (angle matrix) • normalDisk matrix; Cartan.FoldedBindingDisk.EquatorialJet center ∧ Cartan.FoldedBindingDisk.Agrees center (Cartan.FoldedBindingDisk.sectionSample (fun beta label => Real.cos (phase beta label) • ray beta label + Real.sin (phase beta label) • normal beta label))

end Cartan.Spec

import Cartan.Spec.smooth_sheet_limit_ambient_offsets
import Cartan.Lib.SheetWindowGeometry
import Cartan.Lib.SheetWindowProjectedCover
import Cartan.Lib.SheetProjectedOffset
import Cartan.Lib.SheetScalarExtension

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open FoldedGateSheetLimits FoldedGateImages SheetWindowRetraction

theorem smooth_sheet_limit_ambient_offsets : Cartan.Spec.smooth_sheet_limit_ambient_offsets := by
  classical
  intro dim surfaces limit sphere sheets
  obtain ⟨normal, unit, radius, tube⟩ := SheetWindowGeometry.sphereImage_tube sphere
  obtain ⟨region, foot, angle, opened, contains, footSmooth, angleSmooth, center, projects⟩ :=
    SheetWindowGeometry.global_tube_readers tube
  have fixed : EqOn foot id (carrier limit) := fun {_} hp => (center _ hp).1
  have captured := eventually_subset sheets.1 opened contains
  have lands : ∀ᶠ index in atTop, MapsTo foot (carrier (surfaces index)) (carrier limit) := by
    filter_upwards [captured] with index withinRegion
    rintro _ ⟨query, onSheet, rfl⟩
    exact (projects query (withinRegion ⟨query, onSheet, rfl⟩)).1
  have lifts := SheetWindowProjectedCover.eventually_lifts sheets footSmooth fixed lands
  let pick := fun index (base : Vec (dim + 6)) =>
    if hit : ∃ point ∈ carrier (surfaces index), foot point = base then hit.choose else 0
  have pickMem (index) (base) (hit : ∃ point ∈ carrier (surfaces index), foot point = base) :
      pick index base ∈ carrier (surfaces index) ∧ foot (pick index base) = base := by
    simpa only [pick, dite_eq_left hit] using hit.choose_spec
  have preimages : ∀ᶠ index in atTop, (∀ base ∈ carrier limit,
        pick index base ∈ carrier (surfaces index) ∧ foot (pick index base) = base) ∧
      ∀ point ∈ carrier (surfaces index), pick index (foot point) = point := by
    filter_upwards [lifts, lands] with index liftAt land
    constructor
    · intro base hb
      obtain ⟨lift, _, onSheet, hf, _⟩ := liftAt base hb
      exact pickMem index base ⟨lift base, onSheet, hf⟩
    · intro point hp
      obtain ⟨lift, _, _, _, unique⟩ := liftAt (foot point) (land hp)
      have hs := pickMem index (foot point) ⟨point, hp, rfl⟩
      exact (unique.self_of_nhds _ hs.1 hs.2).symm.trans (unique.self_of_nhds point hp rfl)
  let offset := fun index => angle ∘ pick index
  have reads : ∀ᶠ index in atTop, ∀ point ∈ carrier (surfaces index), offset index (foot point) = angle point :=
    preimages.mono fun index data point hp => congrArg angle (data.2 point hp)
  obtain ⟨extensions, smooth, agrees, vanishes⟩ := SheetScalarExtension.extend_vanishing_jets
    (compact_carrier limit) offset (SheetProjectedOffset.local_offset sheets footSmooth angleSmooth fixed
      (fun base member => (center base member).2) lands offset reads)
  refine ⟨normal, extensions, unit, smooth, ?_, vanishes⟩
  filter_upwards [captured, preimages, reads, agrees] with index withinRegion fiber read agree
  ext query
  constructor
  · intro onSheet
    have member : query.val ∈ carrier (surfaces index) := ⟨query, onSheet, rfl⟩
    obtain ⟨baseMem, ray⟩ := projects query (withinRegion member)
    refine ⟨foot query.val, baseMem, ?_⟩
    change Round.normalPoint (foot query.val) (normal (foot query.val)) (extensions index (foot query.val)) = query.val
    rwa [agree baseMem, read query.val member, eq_comm]
  · rintro ⟨base, hb, eq⟩
    obtain ⟨member, footEq⟩ := fiber.1 base hb
    obtain ⟨lift, liftMem, liftVal⟩ := member
    have liftInside := withinRegion (show lift.val ∈ carrier (surfaces index) from ⟨lift, liftMem, rfl⟩)
    have ray := (projects lift liftInside).2
    change Round.normalPoint base (normal base) (extensions index base) = query.val at eq
    rw [agree hb] at eq
    rw [liftVal, footEq] at ray
    exact (Subtype.ext (liftVal.trans (ray.trans eq)) : lift = query) ▸ liftMem

end Cartan.Proof

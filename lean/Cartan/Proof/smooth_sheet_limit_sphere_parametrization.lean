import Cartan.Spec.smooth_sheet_limit_sphere_parametrization
import Cartan.Lib.SheetWindowProjectedCover

open Set Filter

namespace Cartan.Proof

open SheetWindowRetraction SheetWindowSphereTransport SheetWindowProjectedCover

theorem smooth_sheet_limit_sphere_parametrization : Cartan.Spec.smooth_sheet_limit_sphere_parametrization := by
  intro dim surfaces limit spheres sheets
  obtain ⟨retract, region, regular, fixed, opened, contains, maps⟩ := smooth_retraction sheets
  have lands := (eventually_subset sheets.1 opened contains).mono fun _ sub => maps.mono_left sub
  obtain ⟨index, mapsSheet, lifts⟩ := (lands.and (eventually_lifts sheets regular fixed lands)).exists
  exact sphere_image_of_lifts (spheres index) regular mapsSheet lifts

end Cartan.Proof

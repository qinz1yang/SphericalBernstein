import Cartan.Lib.FoldedFocalMeridianCoordinates
import Cartan.Lib.FoldedGateSpeedTransfer

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Cartan.FoldedSignedSpeedRayChart

open Folded SharpContinuation FoldedCenterPreparation FoldedFocalMeridianCoordinates

abbrev Site := ℝ × ℝ

def graphSite (height : Field ℝ) (site : Site) : Input := (site, uncurry height site)

def chart {dim : ℕ} (data : MovingData) (rows : BandRows) (param : ℝ) (axis : Vec dim) :
    Input → Vec (dim + 6) := meridianPoint axis ∘ tubeMap data rows param

def vertical {amb : ℕ} (ray : Input → Vec amb) (point : Input) : Vec amb :=
  fderiv ℝ ray point (0, 1)

def factor {amb : ℕ} (ray : Input → Vec amb) (normal : Vec amb → Vec amb) (point : Input) :=
  ⟪vertical ray point, normal (ray point)⟫_ℝ

theorem vertical_rate {amb : ℕ} {ray : Input → Vec amb} {site : Site} {angle : ℝ}
    (smooth : DifferentiableAt ℝ ray (site,angle)) :
    HasDerivAt (fun amount => ray (site,amount)) (vertical ray (site,angle)) angle :=
  smooth.hasFDerivAt.comp_hasDerivAt angle ((hasDerivAt_const angle site).prodMk (hasDerivAt_id angle))

theorem vertical_smooth {amb : ℕ} {ray : Input → Vec amb} {point : Input}
    (smooth : ContDiffAt ℝ ∞ ray point) : ContDiffAt ℝ ∞ (vertical ray) point :=
  (smooth.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := ((0,1) : Input)))

variable {data : MovingData} {rows : BandRows} {param : ℝ} {dim : ℕ}

theorem tube_graphSite (height : Field ℝ) (site : Site) : tubeMap data rows param (graphSite height site) =
    FoldedTestPackedPath.meridian data rows param height site := by
  simp only [tubeMap, graphSite, comp_apply, FoldedTestPackedPath.meridian, logInput, FoldedTestPackedPath.input]

attribute [local irreducible] tubeMap FoldedTestPackedPath.meridian meridianPoint

theorem chart_smooth (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : Vec dim} (unit : ‖axis‖ = 1) (point : Input) (valid : point.1.2 ∈ labels) :
    ContDiffAt ℝ ∞ (chart data rows param axis) point :=
  (PhysicalGraphPlacement.meridian axis unit).toContinuousLinearMap.contDiff.contDiffAt.comp point
    (tube_smooth positive tube cap buffer point valid)

theorem chart_unit (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : Vec dim} (unit : ‖axis‖ = 1) (site : Site) (valid : site.2 ∈ labels) (amount : ℝ) :
    ‖chart data rows param axis (site,amount)‖ = 1 := by
  change ‖PhysicalGraphPlacement.meridian axis unit _‖ = 1
  rw [LinearIsometry.norm_map, tube_constant]
  exact FoldedTestPackedPath.meridian_unit positive tube cap buffer _ site valid

theorem chart_mem (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (cap : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    {height force phase map} (solution : Solution dim (roundSection data rows) force phase map height)
    {axis : Vec dim} (unit : ‖axis‖ = 1) (site : Site) (valid : site.2 ∈ labels) :
    chart data rows (parameter dim) axis (graphSite height site) ∈ Round.inSpace (range map) := by
  rw [chart, comp_apply, tube_graphSite, ← FoldedOrbitSymmetries.act_identity (meridianPoint axis _)]
  exact contains positive tube cap buffer solution site valid axis unit 1

theorem model_eq_tube (positive : 0 < param) (tube : BufferedTube data param)
    (buffer : SectionBuffer (roundSection data rows)) (height : Field ℝ) (site : Site) (valid : site.2 ∈ labels) :
    FoldedLogMeridianModel.model param (roundSection data rows) height site.1 site.2 =
      tubeMap data rows param (graphSite height site) := by
  obtain ⟨inside,pos,level⟩ := FoldedSquareInverse.sectionBeta_facts buffer site.1 valid
  rw [tube_graphSite, (FoldedLogMeridianModel.model_eq_sample positive tube buffer height site.1 valid).2,
    FoldedTestPackedPath.graph_eq positive tube buffer height inside valid, FoldedLogMeridianModel.log_of_level pos level]

end Cartan.FoldedSignedSpeedRayChart

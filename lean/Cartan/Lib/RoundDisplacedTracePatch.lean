import Cartan.Lib.RoundNormalAreaImage
import Cartan.Lib.RoundNormalAreaChartLaw
import Cartan.Lib.RoundPrescribedPatchTrace
import Cartan.Lib.RoundPatchNormalLine
import Cartan.Lib.NormalGraphJets

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.RoundDisplacedTracePatch

open Round NormalTube RoundAreaTransport

set_option maxHeartbeats 900000

theorem displaced_at {dim : ℕ} {surface : Set (Sphere (dim + 1))} {normal : Vec (dim + 2) → Vec (dim + 2)}
    {height : Vec (dim + 2) → ℝ} {radius : ℝ} (tube : TubeData surface normal radius)
    (closed : ClosedSurface dim surface) (unit : UnitNormal dim (inSpace surface) normal)
    (smooth : SmoothAlong dim (inSpace surface) height) (small : ∀ point ∈ inSpace surface, |height point| < radius)
    {patch : Patch dim (dim + 2)} {point : Vec (dim + 2)} (here : patch.At (inSpace surface) point) :
    (⟨graphChart patch.chart (normal ∘ patch.chart) (height ∘ patch.chart), patch.base⟩ : Patch dim (dim + 2)).At
      (inSpace (graph surface normal height)) (normalPoint point (normal point) (height point)) := by
  obtain ⟨location, domain, member, param⟩ := here
  let baseChart : IsNormalChart (inSpace surface) normal patch.chart domain := ⟨param, tube.sphere, unit⟩
  let moved := displace normal height
  let original := inSpace surface
  let image := inSpace (graph surface normal height)
  let chart := fun coord : domain => (⟨patch.chart coord, baseChart.mem coord.2⟩ : original)
  let shift := fun value : original => moved value.val
  have openChart : IsOpenEmbedding chart := chart_openEmbedding param (fun _ => baseChart.mem)
  have embedded : IsEmbedding shift := (displace_closedEmbedding tube closed unit smooth small).isEmbedding
  have target : range shift = image := by
    rw [show image = moved '' original from displace_image tube]
    exact Set.range_domRestrict moved original
  have relOpen : IsOpen (range chart) := openChart.isOpen_range
  obtain ⟨region, opened, regionEq⟩ := embedded.isInducing.isOpen_iff.mp relOpen
  change (⟨moved ∘ patch.chart, patch.base⟩ : Patch dim (dim + 2)).At image (moved point)
  refine ⟨congrArg moved location, domain, member, param.1, ?_, ?_, ?_, region, opened, ?_⟩
  · exact baseChart.contDiffOn_comp (smoothAlong_displace unit smooth)
  · intro coord hc
    exact displace_chart_injective (height := height) tube smooth small baseChart hc
  · change IsEmbedding (shift ∘ chart)
    exact embedded.comp openChart.isEmbedding
  · change (moved ∘ patch.chart) '' domain = image ∩ region
    rw [← target]
    ext value
    constructor
    · rintro ⟨coord, hc, rfl⟩
      have hit : chart ⟨coord, hc⟩ ∈ shift ⁻¹' region := by rw [regionEq]; exact mem_range_self _
      exact ⟨⟨chart ⟨coord, hc⟩, rfl⟩, hit⟩
    · rintro ⟨⟨source, rfl⟩, hit⟩
      have originalHit : source ∈ range chart := regionEq ▸ (show source ∈ shift ⁻¹' region from hit)
      obtain ⟨coord, rfl⟩ := originalHit
      exact ⟨coord, coord.2, rfl⟩

end Cartan.RoundDisplacedTracePatch

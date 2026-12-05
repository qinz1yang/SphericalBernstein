import Cartan.Lib.RoundNormalAreaImage
import Cartan.Lib.RoundNormalSetup
import Cartan.Lib.RoundPatchLocalRetraction

noncomputable section

open Set Function Topology Filter
open scoped ContDiff

namespace Cartan.FoldedSheetGraphPatch

open Round RoundAreaTransport

variable {dim : ℕ} {base : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)}
  {height : Vec (dim+6) → ℝ}

abbrev lifted (patch : Patch (dim+4) (dim+6)) (normal : Vec (dim+6) → Vec (dim+6))
    (height : Vec (dim+6) → ℝ) : Patch (dim+4) (dim+6) :=
  ⟨graphChart patch.chart (normal ∘ patch.chart) (height ∘ patch.chart), patch.base⟩

theorem carrier_image (closed : ClosedSurface (dim+4) base) (unit : UnitNormal (dim+4) (inSpace base) normal) :
    inSpace (graph base normal height) = displace normal height '' inSpace base := by
  change Subtype.val '' (Subtype.val ⁻¹' _) = _
  rw [image_preimage_eq_of_subset (RoundVar.graph_image_subset closed unit height)]
  rfl

set_option maxHeartbeats 1200000 in
theorem geometry (closed : ClosedSurface (dim+4) base) (connected : IsConnected base)
    (unit : UnitNormal (dim+4) (inSpace base) normal) (smooth : ContDiff ℝ ∞ height)
    (foot : Vec (dim+6) → Vec (dim+6))
    (recovers : ∀ point ∈ inSpace base, foot (displace normal height point) = point)
    (footReg : ∀ point ∈ inSpace base, DifferentiableAt ℝ foot (displace normal height point)) :
    ClosedSurface (dim+4) (graph base normal height) ∧ IsConnected (graph base normal height) ∧
      ∀ point (patch : Patch (dim+4) (dim+6)), patch.At (inSpace base) point →
        (lifted patch normal height).At (inSpace (graph base normal height)) (displace normal height point) := by
  classical
  let move := displace normal height
  let carrier := inSpace base
  have image : inSpace (graph base normal height) = move '' carrier := carrier_image closed unit
  have smoothAlong : SmoothAlong (dim+4) carrier move := smoothAlong_displace unit
    (fun _ patch here => smooth.contDiffAt.comp patch.base here.smoothAt)
  have cont : ContinuousOn move carrier := continuousOn_of_chartwise closed.2.2 (fun _ => RoundVar.norm_of_mem_inSpace)
    unit (fun patch here => (smoothAlong _ patch here).continuousAt)
  have compact : IsCompact carrier := closed.2.1.image continuous_subtype_val
  let : CompactSpace carrier := isCompact_iff_compactSpace.mp compact
  let fromBase := fun point : carrier => move point.val
  have embedded : IsEmbedding fromBase := by
    apply (continuousOn_iff_continuous_domRestrict.mp cont).isClosedEmbedding _ |>.isEmbedding
    intro left right same
    exact Subtype.ext ((recovers left left.2).symm.trans ((congrArg foot same).trans (recovers right right.2)))
  have patches (point) (patch : Patch (dim+4) (dim+6)) (here : patch.At carrier point) :
      (lifted patch normal height).At (inSpace (graph base normal height)) (move point) := by
    obtain ⟨atPoint,dom,atBase,param⟩ := here
    obtain ⟨opened,chartReg,chartRank,chartEmb,region,regionOpen,chartImage⟩ := param
    have member {coord} (hit : coord ∈ dom) : patch.chart coord ∈ carrier :=
      ((chartImage ▸ mem_image_of_mem patch.chart hit) : patch.chart coord ∈ carrier ∩ region).1
    let chart := move ∘ patch.chart
    have chartSmooth (coord) (hit : coord ∈ dom) : ContDiffAt ℝ ∞ chart coord :=
      smoothAlong _ ⟨patch.chart,coord⟩ ⟨rfl,dom,hit,opened,chartReg,chartRank,chartEmb,region,regionOpen,chartImage⟩
    refine ⟨congrArg move atPoint,dom,atBase,opened,fun coord hit => (chartSmooth coord hit).contDiffWithinAt,?_,?_,?_⟩
    · intro coord hit
      have near : foot ∘ chart =ᶠ[𝓝 coord] patch.chart := by
        filter_upwards [opened.mem_nhds hit] with arg belongs using recovers _ (member belongs)
      have derivEq := near.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp (f := chart) (g := foot) coord (footReg _ (member hit)) ((chartSmooth coord hit).differentiableAt (by simp))] at derivEq
      intro left right same
      apply chartRank coord hit
      rw [← derivEq]
      exact congrArg (fderiv ℝ foot (chart coord)) same
    · let inBase : dom → carrier := fun coord => ⟨patch.chart coord.val, member coord.2⟩
      have baseEmb : IsEmbedding inBase := chartEmb.codRestrict carrier (fun coord => member coord.2)
      change IsEmbedding (fromBase ∘ inBase)
      exact embedded.comp baseEmb
    · obtain ⟨ambient,openAmbient,preimage⟩ := embedded.isInducing.isOpen_iff.mp
        (regionOpen.preimage (continuous_subtype_val (p := fun val => val ∈ carrier)))
      refine ⟨ambient,openAmbient,?_⟩
      change (move ∘ patch.chart) '' dom = _
      rw [image_comp,chartImage,image]
      ext target
      constructor
      · rintro ⟨source,⟨onBase,inRegion⟩,rfl⟩
        refine ⟨⟨source,onBase,rfl⟩,?_⟩
        exact (Set.ext_iff.mp preimage (⟨source,onBase⟩ : carrier)).mpr inRegion
      · rintro ⟨⟨source,onBase,rfl⟩,inRegion⟩
        exact ⟨source,⟨onBase,(Set.ext_iff.mp preimage (⟨source,onBase⟩ : carrier)).mp inRegion⟩,rfl⟩
  have conn : IsConnected (inSpace (graph base normal height)) := by
    rw [image]
    exact (connected.image _ continuous_subtype_val.continuousOn).image move cont
  have nonempty : (graph base normal height).Nonempty := by
    obtain ⟨_, target, belongs, _⟩ := conn.nonempty
    exact ⟨target,belongs⟩
  have graphCompact : IsCompact (inSpace (graph base normal height)) := by rw [image]; exact compact.image_of_continuousOn cont
  refine ⟨⟨nonempty, IsInducing.subtypeVal.isCompact_iff.mpr graphCompact,?_⟩,
    ⟨nonempty, IsInducing.subtypeVal.isPreconnected_image.mp conn.isPreconnected⟩,patches⟩
  intro target member
  obtain ⟨point,onBase,rfl⟩ := image ▸ member
  obtain ⟨patch,here⟩ := closed.2.2 point onBase
  exact ⟨_,patches point patch here⟩

end Cartan.FoldedSheetGraphPatch

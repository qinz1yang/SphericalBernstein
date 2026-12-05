import Cartan.Spec.folded_signed_test_graph_realization
import Cartan.Lib.FoldedTestGraphImages
import Cartan.Lib.FoldedTestDisplacementGerms
import Cartan.Lib.RoundCompactSampleDeformation

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedChamberAreaPath FoldedTestPackedPath FoldedTestGraphImages

set_option maxHeartbeats 1600000

theorem folded_signed_test_graph_realization : Cartan.Spec.folded_signed_test_graph_realization := by
  intro data dim hd param tube rows cap sectionMap buffer height hc _ odd bound test surface
  have positive : 0 < parameter dim := by
    have large : (8 : ℝ) ≤ dim := by exact_mod_cast hd
    unfold parameter; exact div_pos (by norm_num) (by linarith)
  have size (site : Site) (hl : site.2 ∈ labels) : |uncurry height site| ≤ 1/2^18 :=
    (bound site.1 site.2 hl).trans (by norm_num)
  let path := oddLine height test
  let sets := fun amp => graphRange dim sectionMap (path amp)
  let values := fun amp => points dim data rows param (path amp)
  let support := carrier dim data rows param height test
  have zero : path 0 = height := odd_zero height test
  have initial : sets 0 = surface := congrArg (graphRange dim sectionMap) zero
  have initialValues : values 0 = points dim data rows param height := congrArg (points dim data rows param) zero
  obtain ⟨compact,inside⟩ := carrier_data positive tube cap buffer hc test
  have supportInside : support ⊆ Round.inSpace (sets 0) ∩ Polar.regularBand dim := by rw [initial]; exact inside
  have fixed : ∀ amp index, values 0 index ∉ support → values amp index = values 0 index := by
    rw [initialValues]
    intro amp index outside
    have off : index.val.1 ∉ sites test := fun hs => outside ⟨index.val,⟨hs,index.property.2⟩,rfl⟩
    have unchanged : path amp index.val.1.1 index.val.1.2 = height index.val.1.1 index.val.1.2 := by
      change height _ _ + amp * speed test index.val.1 = _
      rw [speed_zero off,mul_zero,add_zero]
    have sameInput : input (path amp) index.val.1 = input height index.val.1 :=
      congrArg (fun val : ℝ => (FoldedPhysicalParallelCoordinates.timeAxis index.val.1.1,index.val.1.2,val)) unchanged
    exact congrArg (fun p => MeridianAngularSampling.sample (FoldedAngularReflectionLaw.packedChart data rows param p) index.val.2) sameInput
  have germs : ∀ point ∈ support, ∀ amp : ℝ, ∃ germ : ℝ × Vec (dim+6) → Vec (dim+6),
      (∀ᶠ arg in 𝓝 (amp,point), ContDiffAt ℝ ∞ germ arg) ∧
        ∀ᶠ arg in 𝓝 (amp,point), ∀ index : domain dim, values 0 index = arg.2 → germ arg = values arg.1 index := by
    rintro _ ⟨⟨site,angle⟩,⟨inSites,inAngles⟩,rfl⟩ amp
    obtain ⟨germ,regular,agreement⟩ := FoldedTestDisplacementGerms.displacement (dim := dim) (site := site) (angle := angle) positive tube cap buffer size test inSites inAngles amp
    refine ⟨germ,regular,?_⟩
    filter_upwards [agreement] with arg agrees
    intro index same
    rw [initialValues] at same
    exact agrees index.val.1 index.val.2 index.property.1.2 index.property.2 same
  have closures (amp : ℝ) : Round.inSpace (sets amp) = closure (range (values amp)) := closed_image positive tube cap buffer (path amp)
  have symmetries (amp : ℝ) : Polar.Invariant dim (sets amp) ∧ sigma '' sets amp = sets amp := odd_symmetries dim data rows odd test amp
  obtain ⟨family,signed,images⟩ := RoundCompactSampleDeformation.signed (dim := dim) (Index := domain dim) sets values closures symmetries
    (support := support) compact supportInside fixed germs
  rw [initial] at signed images
  exact ⟨family,signed,images.eventuallyEq⟩

end Cartan.Proof

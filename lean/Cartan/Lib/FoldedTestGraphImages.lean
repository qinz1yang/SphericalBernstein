import Cartan.Lib.FoldedTestPackedPath
import Cartan.Lib.FoldedTestOrbitCoordinates
import Cartan.Lib.FoldedEndpointOrbitClosure
import Cartan.Lib.CylinderLocationCoordinates

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Cartan.FoldedTestGraphImages

open Folded FoldedCenterPreparation SharpContinuation FoldedTestPackedPath MeridianAngularSampling MeridianAngularFiber
open FoldedPhysicalParallelCoordinates FoldedSquareInverse FoldedAngularReflectionLaw FoldedChamberAreaPath

def plot (dim : ℕ) (data : MovingData) (rows : BandRows) (param : ℝ) (height : Field ℝ) (arg : Site × Vec (dim+5)) :=
  sample (meridian data rows param height arg.1) arg.2

def domain (dim : ℕ) : Set (Site × Vec (dim+5)) := (univ ×ˢ labels) ×ˢ angles dim

def points (dim : ℕ) (data : MovingData) (rows : BandRows) (param : ℝ) (height : Field ℝ) (arg : domain dim) :=
  plot dim data rows param height arg.val

theorem sample_image {dim : ℕ} {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (height : Field ℝ) : Round.inSpace (FoldedEndpointOrbitClosure.samples dim (physicalAngularGraph param (roundSection data rows) height)) =
      range (points dim data rows param height) := by
  ext target
  constructor
  · rintro ⟨sp,⟨beta,hb,label,hl,orbit⟩,rfl⟩
    let site := (FoldedEndpointRadialWeights.logRadius (roundSection data rows beta label 2),label)
    have eqn := graph_eq positive tube buffer height hb hl
    change physicalAngularGraph param (roundSection data rows) height beta label = meridian data rows param height site at eqn
    rw [eqn] at orbit
    have mem : sp.val ∈ Subtype.val '' meridianOrbit dim (meridian data rows param height site) := ⟨sp,orbit,rfl⟩
    rw [← orbit_image (meridian_unit positive tube cap buffer height site hl)] at mem
    obtain ⟨angle, member, eq⟩ := mem
    exact ⟨⟨(site,angle),⟨⟨trivial,hl⟩,member⟩⟩,eq⟩
  · rintro ⟨⟨⟨site,angle⟩,mem⟩,rfl⟩
    obtain ⟨beta,hb,eqn⟩ := sample_beta positive tube buffer height site mem.1.2
    have orbit := (orbit_image (dim := dim) (meridian_unit positive tube cap buffer height site mem.1.2)) ▸
      (mem_image_of_mem (sample (meridian data rows param height site)) mem.2)
    obtain ⟨sp,member,eq⟩ := orbit
    exact ⟨sp,⟨beta,hb,site.2,mem.1.2,eqn ▸ member⟩,eq⟩

theorem closed_image {dim : ℕ} {data : MovingData} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    {rows : BandRows} (cap : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    (height : Field ℝ) : Round.inSpace (graphRange dim (roundSection data rows) height) =
      closure (range (points dim data rows (parameter dim) height)) := by
  rw [← sample_image positive tube cap buffer height]
  exact ((Metric.isClosed_sphere.isClosedEmbedding_subtypeVal).closure_image_eq _).symm

def carrier (dim : ℕ) (data : MovingData) (rows : BandRows) (param : ℝ) (height : Field ℝ) (test : chamberTests) :=
  plot dim data rows param height '' (sites test ×ˢ angles dim)

theorem continuous_plot {dim : ℕ} {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {height : Field ℝ} (hc : ContinuousOn (uncurry height) (univ ×ˢ labels)) :
    ContinuousOn (plot dim data rows param height) (domain dim) := by
  have inputs : ContinuousOn (input height) (univ ×ˢ labels) :=
    (axis_smooth.continuous.comp continuous_fst).continuousOn.prodMk (continuous_snd.continuousOn.prodMk hc)
  have mer : ContinuousOn (meridian data rows param height) (univ ×ˢ labels) := by
    intro site hs
    exact ContinuousAt.comp_continuousWithinAt (f := input height) (g := packedChart data rows param)
      (packed_smooth positive tube cap buffer (p := input height site)
        ((timeAxis_sq site.1).trans_lt (logSquare_mem site.1).2) hs.2).continuousAt (inputs site hs)
  have first : ContinuousOn (meridian data rows param height ∘ Prod.fst) (domain dim) :=
    mer.comp continuous_fst.continuousOn (fun _ h => h.1)
  exact (sample_smooth dim).continuous.comp_continuousOn (f := fun p : Site × Vec (dim+5) => (meridian data rows param height p.1,p.2))
    (first.prodMk continuous_snd.continuousOn)

theorem band_sample {dim : ℕ} {mer : Vec 4} (unit : ‖mer‖ = 1) (ax : mer 2 ∈ Ioo (0:ℝ) 1)
    {angle : Vec (dim+5)} (hf : angle ∈ angles dim) : sample mer angle ∈ Polar.regularBand dim := by
  let point := sample mer angle
  have normPoint : ‖point‖ = 1 := (sample_norm mer hf).trans unit
  have normFront : ‖Cylinder.axialPart dim point‖ = mer 2 := FoldedTestOrbitCoordinates.axisSize_sample mer hf ax.1.le
  have partition := Cylinder.norm_join_sq' (Cylinder.axialPart dim point) (Round.nonaxial dim point)
  rw [Cylinder.join_axialPart_nonaxial',normPoint,normFront] at partition
  change ‖Round.nonaxial dim point‖ ∈ Ioo (0:ℝ) 1
  constructor
  · nlinarith only [partition,norm_nonneg (Round.nonaxial dim point),mul_pos (sub_pos.mpr ax.2) (by linarith [ax.1] : 0 < 1+mer 2)]
  · nlinarith only [partition,sq_pos_of_pos ax.1,sq_nonneg (‖Round.nonaxial dim point‖-1)]

theorem carrier_data {dim : ℕ} {data : MovingData} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    {rows : BandRows} (cap : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    {height : Field ℝ} (hc : ContinuousOn (uncurry height) (univ ×ˢ labels)) (test : chamberTests) :
    let support := carrier dim data rows (parameter dim) height test
    IsCompact support ∧ support ⊆ Round.inSpace (graphRange dim (roundSection data rows) height) ∩ Polar.regularBand dim := by
  have hd : sites test ×ˢ angles dim ⊆ domain dim := fun p hp =>
    ⟨⟨trivial,Ioo_subset_Icc_self (interior_label (sites_interior hp.1))⟩,hp.2⟩
  refine ⟨((sites_compact test).prod (angles_compact dim)).image_of_continuousOn ((continuous_plot positive tube cap buffer hc).mono hd), ?_⟩
  rintro _ ⟨⟨site,angle⟩,mem,rfl⟩
  rw [closed_image positive tube cap buffer height]
  exact ⟨subset_closure (mem_range_self (⟨(site,angle),hd mem⟩ : domain dim)),
    band_sample (meridian_unit positive tube cap buffer height site (hd mem).1.2) (meridian_axis positive height site) mem.2⟩

theorem odd_zero (height : Field ℝ) (test : chamberTests) : oddLine height test 0 = height := by
  funext time label; simp [oddLine]

theorem odd_symmetries (dim : ℕ) (data : MovingData) (rows : BandRows) {height : Field ℝ}
    (odd : ∀ time label, label ∈ labels → height time (-label) = -height time label) (test : chamberTests) (amp : ℝ) :
    let surface := graphRange dim (roundSection data rows) (oddLine height test amp)
    Polar.Invariant dim surface ∧ sigma '' surface = surface := by
  refine ⟨FoldedEndpointOrbitClosure.invariant_closure dim _,FoldedEndpointOrbitClosure.reflection_closure dim _ ?_⟩
  apply FoldedEndpointSignedGraph.graph_reflect
  intro time label hl
  simp only [oddLine,odd time label hl,neg_neg]; ring

end Cartan.FoldedTestGraphImages

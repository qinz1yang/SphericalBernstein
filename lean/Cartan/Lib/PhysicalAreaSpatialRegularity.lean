import Cartan.Lib.PhysicalAreaChamberJets
import Cartan.Lib.PhysicalAreaChamberMeasure
import Cartan.Lib.PhysicalChamberCoefficientContinuity

noncomputable section

open Set Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.PhysicalAreaSpatialRegularity

open PhysicalAreaChamberJets PhysicalAreaChamberMeasure PhysicalDistanceMassForms PhysicalDistanceHomotopy
open PhysicalSectionRealization PhysicalChamberForms PhysicalChamberJets PhysicalChamberOrbitSigns

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem normal_regular (tube : PhysicalSignedTube.SignedTube dim center normal) (site : Site) :
    ContDiffAt ℝ 3 (Function.uncurry (compactNormal (physicalPoint center))) site.val := by
  obtain ⟨parametrize, _, _, realizes, smooth, _⟩ := tube.parametrization
  have extSmooth : ContDiff ℝ 3 (fun point : ℝ × ℝ => readSection dim (normal (parametrize (sourceFoot dim point)).val)) :=
    contMDiff_iff_contDiff.mp <| ((readSection_smooth dim).of_le (by norm_num)).contMDiff.comp <|
      smooth.comp ((sourceFoot_smooth dim).of_le (by norm_num))
  apply extSmooth.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds site.property] with pair member
  have foot := realizes pair.1 (mem_box member).1 pair.2 (mem_box member).2 1
    (sectionAxis dim) (sectionAxis_unit dim) (sourceFoot dim pair) rfl
  change _ = readSection dim (normal (parametrize (sourceFoot dim pair)).val)
  rw [foot, action_identity, tube.sectionNormal _ _ member _ (sectionAxis_unit dim), meridian_eq_section, read_sectionPoint]
  rfl

theorem displaced_regular (tube : PhysicalSignedTube.SignedTube dim center normal)
    (height : SignedHeight dim center) (site : Site) :
    ContDiffAt ℝ 2 (Function.uncurry (displacedSection dim center height.val)) site.val := by
  have scalarReg := scalar_regular tube height site
  exact (scalarReg.cos.smul ((section_contDiffAt tube site.2).of_le (by norm_num))).add
    (scalarReg.sin.smul ((normal_regular tube site).of_le (by norm_num)))

theorem axis_regular {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]
    {field : Field space} {pair : ℝ × ℝ} {order : ℕ∞ω}
    (reg : ContDiffAt ℝ (order + 1) (Function.uncurry field) pair) (index : Fin 2) :
    ContDiffAt ℝ order (Function.uncurry (derivAxis index field)) pair :=
  (reg.fderiv_right_succ.clm_apply contDiffAt_const).congr_of_eventuallyEq (axis_germ reg (by simp) index)

theorem axis_continuous {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]
    {field : Field space} (reg : ∀ site : Site, ContDiffAt ℝ 2 (Function.uncurry field) site.val) (index : Fin 2) :
    Continuous (restrictField (derivAxis index field)) := continuous_iff_continuousAt.mpr fun site =>
      (axis_regular (order := 1) (reg site) index).continuousAt.comp continuous_subtype_val.continuousAt

theorem graph_density_continuous (tube : PhysicalSignedTube.SignedTube dim center normal)
    (height : SignedHeight dim center) : Continuous (fun site : Site =>
      (physicalGeometry dim (displacedSection dim center height.val) site.1.1 site.1.2).density) := by
  let points := displacedSection dim center height.val
  have cont : Continuous (restrictField points) := continuous_iff_continuousAt.mpr fun site =>
    (displaced_regular tube height site).continuousAt.comp continuous_subtype_val.continuousAt
  have vel := axis_continuous (displaced_regular tube height)
  have gram : Continuous (fun site : Site => (physicalGeometry dim points site.1.1 site.1.2).metric) :=
    continuous_pi fun row => continuous_pi fun col => (vel row).inner (vel col)
  have gapProd : Continuous (fun site : Site => ∏ index : Fin 3, gap (restrictField points site).ofLp index) :=
    continuous_finsetProd _ fun index _ => (gap_continuous index).comp cont
  exact ((gram.matrix_det.sqrt.mul gapProd).mul (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).continuous.comp cont).pow _))

def potential (dim : ℕ) (center : PhysicalCenter) (site : Site) := (geometry dim center site.1.1 site.1.2).potential

def trace (dim : ℕ) (center : PhysicalCenter) (site : Site) := (geometry dim center site.1.1 site.1.2).trace

theorem trace_measurable (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center) :
    Measurable (trace dim center) := by
  let points := physicalPoint center
  have posC : Continuous (restrictField points) := continuous_iff_continuousAt.mpr fun site =>
    (section_contDiffAt tube site.2).continuousAt.comp continuous_subtype_val.continuousAt
  have norC : Continuous (restrictField (compactNormal points)) := continuous_iff_continuousAt.mpr fun site =>
    (normal_regular tube site).continuousAt.comp continuous_subtype_val.continuousAt
  have acc (row col : Fin 2) : Continuous (restrictField (derivAxis row (derivAxis col points))) :=
    axis_continuous (fun site => axis_regular (order := 2) ((section_contDiffAt tube site.2).of_le (by norm_num)) col) row
  have form : Continuous (fun site : Site => (geometry dim center site.1.1 site.1.2).secondForm) :=
    continuous_pi fun row => continuous_pi fun col => (acc row col).inner norC
  have inverse : Continuous (fun site : Site => (geometry dim center site.1.1 site.1.2).metric⁻¹) :=
    continuousOn_iff_continuous_domRestrict.mp bounds.regular.2.1
  have gaps (index : Fin 3) : Measurable (fun site : Site => (geometry dim center site.1.1 site.1.2).gapCurv index) :=
    (((gap_continuous index).comp norC).measurable.div ((gap_continuous index).comp posC).measurable).neg
  have axisEval := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).continuous
  have axial : Measurable (fun site : Site => (geometry dim center site.1.1 site.1.2).axialCurv) :=
    (axisEval.comp norC).measurable.neg.div (axisEval.comp posC).measurable
  exact (((continuous_id.matrix_trace.comp (inverse.mul form)).measurable.add
    (Finset.measurable_sum _ (fun index _ => gaps index))).add (measurable_const.mul axial))

theorem density_pos (bounds : ChamberBounds dim center) (site : Site) : 0 < density dim center site := by
  obtain ⟨lower, _, lo, _, comp⟩ := bounds.comparison
  have labelPos : 0 < Real.cos (3 * site.1.2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [site.2.2.1, Real.pi_pos], by linarith [site.2.2.2]⟩
  exact (mul_pos lo (mul_pos (mul_pos (pow_pos (sin_beta_pos site.2.1) _)
    (pow_pos (cos_beta_pos site.2.1) _)) labelPos)).trans_le (comp _ _ site.2).1

theorem fiber_caps {model : FiberModel dim} (agrees : ModelAgrees model center)
    (bounds : ChamberBounds dim center) (site : Site) : fiberPotential (restrictField model.curv site) ≤ 4393 ∧
      |fiberTrace (restrictField model.curv site)| ≤ 1 / 10 ^ 8 := by
  have data := agrees _ _ site.property
  have caps := bounds.curvature _ _ site.property
  change fiberPotential (model.curv _ _) ≤ _ ∧ |fiberTrace (model.curv _ _)| ≤ _
  rw [data.1, data.2.1]
  constructor
  · exact caps.2.1.trans (by split <;> norm_num)
  · exact caps.2.2.trans (by split <;> norm_num)

end Cartan.PhysicalAreaSpatialRegularity

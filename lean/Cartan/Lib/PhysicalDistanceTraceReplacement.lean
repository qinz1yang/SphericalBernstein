import Cartan.Spec.physical_distance_gated_solution_trace_congruence
import Cartan.Lib.PhysicalDistanceSectionNormal

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Cartan.PhysicalDistanceTraceReplacement

open PhysicalDistanceHomotopy PhysicalDistanceSchauder

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
  {normal : Vec (dim + 6) → Vec (dim + 6)}

private def ChamberEq {Target : Type*} (left right : Field Target) :=
  ∀ beta label, interior beta label → left beta label = right beta label

private theorem derivative_eq {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {left right : Field Target} (agree : ChamberEq left right) (axis : Fin 2) :
    ChamberEq (derivAxis axis left) (derivAxis axis right) := by
  intro beta label inside
  by_cases radial : axis = 0
  · simp only [derivAxis, radial, ↓reduceIte]
    exact Filter.EventuallyEq.deriv_eq ((isOpen_Ioo.eventually_mem inside.1).mono
      (fun pos member => agree pos label ⟨member, inside.2⟩))
  · simp only [derivAxis, radial, ↓reduceIte]
    exact Filter.EventuallyEq.deriv_eq ((isOpen_Ioo.eventually_mem inside.2).mono
      (fun pos member => agree beta pos ⟨inside.1, member⟩))

private theorem sections_eq (tube : PhysicalSignedTube.SignedTube dim center normal)
    {left right : Height dim} (agree : EqOn left right (centerSet dim center)) :
    ChamberEq (sectionHeight dim center left) (sectionHeight dim center right) ∧
      ChamberEq (displacedSection dim center left) (displacedSection dim center right) := by
  have scalar : ChamberEq (sectionHeight dim center left) (sectionHeight dim center right) :=
    fun _ _ inside => agree (PhysicalDistanceSectionNormal.section_data tube inside).1
  exact ⟨scalar, fun beta label inside => by simp only [displacedSection, scalar beta label inside]⟩

omit [NeZero dim] in
private theorem metric_eq {left right : Field (Vec 4)} (agree : ChamberEq left right)
    {beta label : ℝ} (inside : interior beta label) :
    (physicalGeometry dim left beta label).metric = (physicalGeometry dim right beta label).metric := by
  ext first second
  change inner ℝ (derivAxis first left beta label) (derivAxis second left beta label) = _
  rw [derivative_eq agree first beta label inside, derivative_eq agree second beta label inside]
  rfl

theorem graphArea_eq (tube : PhysicalSignedTube.SignedTube dim center normal)
    {left right : Height dim} (agree : EqOn left right (centerSet dim center)) :
    graphArea dim center left = graphArea dim center right := by
  have moved := (sections_eq tube agree).2
  unfold graphArea chamberIntegral
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
  intro beta radial
  apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
  intro label angular
  have inside : interior beta label := ⟨radial, angular⟩
  have metric := metric_eq (dim := dim) moved inside
  change Real.sqrt (physicalGeometry dim _ beta label).metric.det * _ * _ =
    Real.sqrt (physicalGeometry dim _ beta label).metric.det * _ * _
  dsimp only at metric ⊢
  rw [metric]
  change _ * (∏ index : Fin 3, gap ((displacedSection dim center left beta label).ofLp) index) *
      (displacedSection dim center left beta label) 2 ^ (dim - 1) = _
  rw [moved beta label inside]

theorem distanceSquare_eq (tube : PhysicalSignedTube.SignedTube dim center normal)
    {left right : Height dim} (agree : EqOn left right (centerSet dim center))
    {beta label : ℝ} (inside : interior beta label) :
    distanceSquare dim center left beta label = distanceSquare dim center right beta label := by
  obtain ⟨scalar, moved⟩ := sections_eq tube agree
  dsimp only [distanceSquare]
  rw [metric_eq (dim := dim) moved inside, scalar beta label inside,
    show (fun axis => derivAxis axis (sectionHeight dim center left) beta label) = _ from
      funext (fun axis => derivative_eq scalar axis beta label inside)]

theorem gated_solution_trace_congruence : Spec.physical_distance_gated_solution_trace_congruence := by
  intro dim center normal positive tube time radius height representative solved gated agree regular
  let _ : NeZero dim := ⟨positive.ne'⟩
  refine ⟨⟨⟨regular, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro rotation orthogonal point member
    have moved : act rotation orthogonal point ∈ centerSet dim center := by
      change _ ∈ Subtype.val '' PhysicalSignedTube.surface dim center
      rw [← tube.invariantImage rotation orthogonal]
      exact mem_image_of_mem _ member
    rw [agree moved, agree member, solved.1.rotated rotation orthogonal point member]
  · intro point member
    have moved : reflection dim point ∈ centerSet dim center := by
      obtain ⟨foot, inside, rfl⟩ := member
      refine ⟨sigma foot, ?_, rfl⟩
      rw [← tube.reflectedImage]
      exact mem_image_of_mem _ inside
    rw [agree moved, agree member, solved.1.reflected point member]
  · intro test signed
    apply (solved.2 test signed).congr_of_eventuallyEq
    exact .of_forall fun step => graphArea_eq tube (left := representative + step • test)
      (right := height + step • test) fun point member => congrArg (· + step • test point) (agree member)
  · intro point member
    rw [agree member]
    exact gated.1 point member
  · intro beta label inside
    rw [distanceSquare_eq tube agree inside]
    exact gated.2 beta label inside

end Cartan.PhysicalDistanceTraceReplacement

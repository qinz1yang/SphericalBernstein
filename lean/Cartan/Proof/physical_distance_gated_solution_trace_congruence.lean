import Cartan.Spec.physical_distance_gated_solution_trace_congruence
import Cartan.Lib.PhysicalDistanceSectionNormal

namespace Cartan.Proof

open Set Filter Topology PhysicalDistanceHomotopy PhysicalDistanceSchauder

private abbrev ChamberEq {target : Type*} (left right : Cartan.Field target) : Prop :=
  ∀ beta label, Cartan.interior beta label → left beta label = right beta label

private theorem chamber_deriv {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    {left right : Cartan.Field target} (agrees : ChamberEq left right) (axis : Fin 2) :
    ChamberEq (derivAxis axis left) (derivAxis axis right) := by
  intro beta label member
  unfold derivAxis
  split_ifs
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds member.1] with arg inside
    exact agrees arg label ⟨inside, member.2⟩
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds member.2] with arg inside
    exact agrees beta arg ⟨member.1, inside⟩

private theorem chamber_geometry {left right : Cartan.Field (Vec 4)} (agrees : ChamberEq left right)
    (dim : ℕ) {beta label : ℝ} (member : Cartan.interior beta label) :
    (physicalGeometry dim left beta label).metric = (physicalGeometry dim right beta label).metric ∧
    (physicalGeometry dim left beta label).density = (physicalGeometry dim right beta label).density := by
  have speed (axis : Fin 2) := chamber_deriv agrees axis beta label member
  have point := agrees beta label member
  constructor <;> simp only [physicalGeometry, speed, point]

private theorem chamber_section {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    {left right : Height dim} (agrees : EqOn left right (centerSet dim center)) :
    ChamberEq (sectionHeight dim center left) (sectionHeight dim center right) :=
  fun _ _ member => agrees (PhysicalDistanceSectionNormal.section_data tube member).1

private theorem chamber_displaced {dim : ℕ} {center : PhysicalCenter} {left right : Height dim}
    (sections : ChamberEq (sectionHeight dim center left) (sectionHeight dim center right)) :
    ChamberEq (displacedSection dim center left) (displacedSection dim center right) :=
  fun beta label member => congrArg (Round.normalPoint _ _) (sections beta label member)

private theorem chamber_area {dim : ℕ} {center : PhysicalCenter} {left right : Height dim}
    (sections : ChamberEq (sectionHeight dim center left) (sectionHeight dim center right)) :
    graphArea dim center left = graphArea dim center right := by
  unfold graphArea chamberIntegral
  apply congrArg (PhysicalChamberForms.calibration dim * ·)
  apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
  intro beta hbeta
  apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
  intro label hlabel
  exact (chamber_geometry (chamber_displaced sections) dim ⟨hbeta, hlabel⟩).2

private theorem chamber_distance {dim : ℕ} {center : PhysicalCenter} {left right : Height dim}
    (sections : ChamberEq (sectionHeight dim center left) (sectionHeight dim center right)) :
    ChamberEq (distanceSquare dim center left) (distanceSquare dim center right) := by
  intro beta label member
  have metric := (chamber_geometry (chamber_displaced sections) dim member).1
  have speed (axis : Fin 2) := chamber_deriv sections axis beta label member
  simp only [distanceSquare, metric, speed, sections beta label member]

theorem physical_distance_gated_solution_trace_congruence :
    Cartan.Spec.physical_distance_gated_solution_trace_congruence := by
  intro dim center normal positive tube time radius height representative solves gate agrees regular
  letI : NeZero dim := ⟨Nat.ne_of_gt positive⟩
  obtain ⟨signed, variation⟩ := solves
  constructor
  · refine ⟨⟨regular, ?_, ?_⟩, ?_⟩
    · intro rotation orthogonal point member
      have stable : act rotation orthogonal '' centerSet dim center = centerSet dim center :=
        tube.invariantImage rotation orthogonal
      have moved := stable ▸ mem_image_of_mem (act rotation orthogonal) member
      rw [agrees moved, agrees member, signed.rotated rotation orthogonal point member]
    · intro point member
      have reflected : reflection dim point ∈ centerSet dim center := by
        obtain ⟨source, belongs, rfl⟩ := member
        exact ⟨sigma source, tube.reflectedImage ▸ mem_image_of_mem sigma belongs, rfl⟩
      rw [agrees reflected, agrees member, signed.reflected point member]
    · intro test signedTest
      have sameArea : (fun step : ℝ => graphArea dim center (representative + step • test)) =
          (fun step : ℝ => graphArea dim center (height + step • test)) := by
        funext step
        apply chamber_area (chamber_section tube ?_)
        intro point member
        exact congrArg (fun value => value + (step • test) point) (agrees member)
      rw [sameArea]
      exact variation test signedTest
  · constructor
    · intro point member
      rw [agrees member]
      exact gate.1 point member
    · intro beta label member
      rw [chamber_distance (chamber_section tube agrees) beta label member]
      exact gate.2 beta label member

end Cartan.Proof

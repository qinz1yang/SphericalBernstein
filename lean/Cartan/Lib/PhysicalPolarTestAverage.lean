import Cartan.Lib.CompactOrbitTestIntegral
import Cartan.Lib.CartanOrbitBlocks
import Cartan.Lib.PolarActionLinearIsometry
import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.RoundReflectionInvolution

noncomputable section

open Set MeasureTheory Topology TopologicalSpace Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.PhysicalPolarTestAverage

abbrev Group (dim : ℕ) := specialOrthogonalGroup (Fin 3) ℝ × orthogonalGroup (Fin dim) ℝ

theorem compact_orthogonal (dim : ℕ) : IsCompact (orthogonalGroup (Fin dim) ℝ : Set (Matrix (Fin dim) (Fin dim) ℝ)) := by
  have box := isCompact_pi_infinite fun _ : Fin dim => isCompact_pi_infinite fun _ : Fin dim =>
    isCompact_Icc (α := ℝ) (a := -1) (b := 1)
  have closed : IsClosed (orthogonalGroup (Fin dim) ℝ : Set (Matrix (Fin dim) (Fin dim) ℝ)) := isClosed_unitary
  apply box.of_isClosed_subset closed
  intro mat member row col
  exact abs_le.mp (entry_norm_bound_of_unitary member row col)

instance groupCompact (dim : ℕ) : CompactSpace (Group dim) := by
  have closedDet : IsClosed {mat : Mat | mat.det = 1} := isClosed_eq (continuous_id (X := Mat)).matrix_det continuous_const
  have compactRot : IsCompact (specialOrthogonalGroup (Fin 3) ℝ : Set Mat) :=
    (compact_orthogonal 3).inter_right closedDet
  letI : CompactSpace (specialOrthogonalGroup (Fin 3) ℝ) := isCompact_iff_compactSpace.mp compactRot
  letI : CompactSpace (orthogonalGroup (Fin dim) ℝ) := isCompact_iff_compactSpace.mp (compact_orthogonal dim)
  infer_instance

instance rotationTopological : IsTopologicalGroup (specialOrthogonalGroup (Fin 3) ℝ) where
  continuous_inv := (continuous_star.comp continuous_subtype_val).subtype_mk _

instance groupMeasurable (dim : ℕ) : MeasurableSpace (Group dim) := borel _

instance groupBorel (dim : ℕ) : BorelSpace (Group dim) := ⟨rfl⟩

instance groupSecondCountable (dim : ℕ) : SecondCountableTopology (Group dim) := by
  have matCount (size : ℕ) : SecondCountableTopology (Matrix (Fin size) (Fin size) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin size → Fin size → ℝ))
  letI := matCount 3
  letI := matCount dim
  change SecondCountableTopology
    (↥(specialOrthogonalGroup (Fin 3) ℝ : Set Mat) × ↥(orthogonalGroup (Fin dim) ℝ : Set (Matrix (Fin dim) (Fin dim) ℝ)))
  infer_instance

def mass (dim : ℕ) : Measure (Group dim) := (Measure.haarMeasure (⊤ : PositiveCompacts (Group dim))).inv

instance probability (dim : ℕ) : IsProbabilityMeasure (mass dim) := by
  constructor
  rw [mass, Measure.inv, Measure.map_apply measurable_inv MeasurableSet.univ, preimage_univ]
  exact Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (Group dim)))

instance rightInvariant (dim : ℕ) : (mass dim).IsMulRightInvariant := by unfold mass; infer_instance

def operator {dim : ℕ} (element : Group dim) : Vec (dim + 6) →L[ℝ] Vec (dim + 6) :=
  (Polar.actLinearIsometry element.1 element.2).toContinuousLinearMap

theorem continuous_operator (dim : ℕ) : Continuous (@operator dim) := by
  apply continuous_clm_apply.mpr
  intro point
  change Continuous (fun element : Group dim => act element.1 element.2 point)
  unfold act conjugate
  apply (coordinates dim).symm.continuous.comp
  fun_prop (disch := positivity)

def average {dim : ℕ} (test : PhysicalDistanceHomotopy.Height dim) (point : Vec (dim + 6)) : ℝ :=
  ∫ element, test (operator element point) ∂mass dim

theorem average_regular {dim : ℕ} {test : PhysicalDistanceHomotopy.Height dim} (ht : ContDiff ℝ 2 test) :
    ContDiff ℝ 2 (average test) :=
  CompactOrbitTestIntegral.contDiff_integral (mass := mass dim) 2
    (field := fun pair : Vec (dim + 6) × (Vec (dim + 6) →L[ℝ] Vec (dim + 6)) => test (pair.2 pair.1))
    (ht.comp (contDiff_snd.clm_apply contDiff_fst))
    (continuous_operator dim)

theorem average_rotated {dim : ℕ} (test : PhysicalDistanceHomotopy.Height dim) (element : Group dim)
    (point : Vec (dim + 6)) : average test (operator element point) = average test point := by
  unfold average
  change (∫ outer : Group dim, test (act outer.1 outer.2 (act element.1 element.2 point)) ∂mass dim) = _
  simp_rw [Polar.act_act]
  exact integral_mul_right_eq_self (μ := mass dim) (fun outer => test (operator outer point)) element

def oddPart {dim : ℕ} (test : PhysicalDistanceHomotopy.Height dim) (point : Vec (dim + 6)) :=
  (1 / 2 : ℝ) * (test point - test (reflection dim point))

theorem oddPart_regular {dim : ℕ} {test : PhysicalDistanceHomotopy.Height dim} (ht : ContDiff ℝ 2 test) :
    ContDiff ℝ 2 (oddPart test) := contDiff_const.mul (ht.sub (ht.comp (reflection dim).contDiff))

def projected {dim : ℕ} (test : PhysicalDistanceHomotopy.Height dim) := average (oddPart test)

theorem projected_signed {dim : ℕ} (center : PhysicalCenter) {test : PhysicalDistanceHomotopy.Height dim}
    (ht : ContDiff ℝ 2 test) : PhysicalDistanceHomotopy.SignedC2 dim center (projected test) := by
  refine ⟨average_regular (oddPart_regular ht), fun rot orth point _ => average_rotated _ (rot,orth) point, ?_⟩
  intro point member
  change (∫ element : Group dim, oddPart test (act element.1 element.2 (reflection dim point)) ∂mass dim) =
    -(∫ element : Group dim, oddPart test (act element.1 element.2 point) ∂mass dim)
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with element
  rw [← Polar.reflection_act]
  let moved := act element.1 element.2 point
  have twice : reflection dim (reflection dim moved) = moved := by
    simp [reflection]; exact (split dim 6).symm_apply_apply moved
  change (1 / 2 : ℝ) * (test (reflection dim moved) - test (reflection dim (reflection dim moved))) = _
  rw [twice]
  change _ = -((1 / 2 : ℝ) * (test moved - test (reflection dim moved)))
  ring

end Cartan.PhysicalPolarTestAverage

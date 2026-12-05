import Cartan.Defs

noncomputable section

open Set Filter MeasureTheory Metric
open scoped InnerProductSpace Topology

namespace Cartan.SphericalAverage

abbrev Group (dim : ℕ) := unitary (Vec dim →L[ℝ] Vec dim)

local instance rotationContinuousStar (dim : ℕ) : ContinuousStar (Vec dim →L[ℝ] Vec dim) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

instance compactGroup (dim : ℕ) : CompactSpace (Group dim) := by
  apply isCompact_iff_compactSpace.mp
  have bound : (unitary (Vec dim →L[ℝ] Vec dim) : Set (Vec dim →L[ℝ] Vec dim)) ⊆ closedBall 0 1 := by
    intro op member
    rw [mem_closedBall, dist_zero_right]
    apply ContinuousLinearMap.opNorm_le_bound op zero_le_one
    intro point
    rw [op.norm_map_of_mem_unitary member, one_mul]
  exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_unitary bound

instance measurableGroup (dim : ℕ) : MeasurableSpace (Group dim) := borel _
instance borelGroup (dim : ℕ) : BorelSpace (Group dim) := ⟨rfl⟩

def haar (dim : ℕ) : Measure (Group dim) := (Measure.haar : Measure (Group dim)).inv

instance haarFinite (dim : ℕ) : IsFiniteMeasure (haar dim) := by unfold haar; infer_instance

instance haarRight (dim : ℕ) : (haar dim).IsMulRightInvariant := by unfold haar; infer_instance

theorem haar_mass_pos (dim : ℕ) : 0 < (haar dim).real univ := by
  unfold haar Measure.real
  rw [Measure.inv, Measure.map_apply measurable_inv MeasurableSet.univ, preimage_univ]
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos Measure.haar univ_nonempty).ne' (measure_ne_top _ _)

def move {dim : ℕ} (rotation : Group dim) (point : Vec dim) := rotation.val point

theorem move_mul {dim : ℕ} (first second : Group dim) (point : Vec dim) :
    move (first * second) point = move first (move second point) := rfl

theorem norm_move {dim : ℕ} (rotation : Group dim) (point : Vec dim) :
    ‖move rotation point‖ = ‖point‖ := Unitary.norm_map rotation point

theorem continuous_move (dim : ℕ) : Continuous (fun pair : Group dim × Vec dim => move pair.1 pair.2) :=
  (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd

theorem exists_move {dim : ℕ} {first second : Vec dim} (hn : ‖first‖ = ‖second‖) :
    ∃ rotation : Group dim, move rotation first = second := by
  let reflect := (ℝ ∙ (first - second))ᗮ.reflection
  refine ⟨Unitary.linearIsometryEquiv.symm reflect, ?_⟩
  exact Submodule.reflection_sub hn

theorem average_independent {dim : ℕ} (field : Vec dim → ℝ) {first second : Vec dim} (hn : ‖first‖ = ‖second‖) :
    (∫ rotation, field (move rotation first) ∂haar dim) = ∫ rotation, field (move rotation second) ∂haar dim := by
  obtain ⟨shift, rfl⟩ := exists_move hn
  exact (integral_mul_right_eq_self (fun g => field (move g first)) shift).symm

end Cartan.SphericalAverage

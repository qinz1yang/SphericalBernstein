import Cartan.Lib.SpherePointwiseChordRank
import Cartan.Lib.PhysicalChamberOrbitChords
import Cartan.Spec.cartan_folded_base_source_coverage

noncomputable section

open Filter Set Metric Manifold Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Frobenius

namespace Cartan.FoldedShapeSphereClosure

set_option maxHeartbeats 1200000

open PhysicalChamberOrbitChords

abbrev length {dim : ℕ} (point : Vec dim) := ‖point‖

theorem bound_of_chords {dim ambient : ℕ} {left right : Sphere dim → Vec ambient}
    {foot : Sphere dim} {bound : ℝ}
    (leftDiff : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec ambient) left foot)
    (rightDiff : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec ambient) right foot)
    (compare : ∀ᶠ other in 𝓝 foot, dist (left other) (left foot) ≤ bound * dist (right other) (right foot))
    (velocity : TangentSpace (𝓡 dim) foot) :
    length (mfderiv (𝓡 dim) 𝓘(ℝ, Vec ambient) left foot velocity) ≤
      bound * length (mfderiv (𝓡 dim) 𝓘(ℝ, Vec ambient) right foot velocity) := by
  let chart := chartAt (Vec dim) foot
  let site := chart foot
  have sourceMem : foot ∈ chart.source := mem_chart_source _ _
  have targetMem : site ∈ chart.target := chart.map_source sourceMem
  have center : chart.symm site = foot := chart.left_inv sourceMem
  have chartDiff := (mdifferentiable_chart (I := 𝓡 dim) foot).symm.mdifferentiableAt targetMem
  have leftAt : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec ambient) left (chart.symm site) := center ▸ leftDiff
  have rightAt : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec ambient) right (chart.symm site) := center ▸ rightDiff
  have near : Tendsto chart.symm (𝓝 site) (𝓝 foot) := center ▸ chartDiff.continuousAt.tendsto
  have localBound : ∀ᶠ arg in 𝓝 site, dist ((left ∘ chart.symm) arg) ((left ∘ chart.symm) site) ≤
      bound * dist ((right ∘ chart.symm) arg) ((right ∘ chart.symm) site) := by
    simpa only [Function.comp_apply, center] using near.eventually compare
  revert velocity
  rw [← center]
  intro velocity
  obtain ⟨before, eqBefore⟩ := (mdifferentiable_chart (I := 𝓡 dim) foot).symm.mfderiv_surjective targetMem velocity
  have estimate := SpherePointwiseChordRank.differential_bound (leftAt.comp site chartDiff).differentiableAt
    (rightAt.comp site chartDiff).differentiableAt localBound before
  have chain (field : Sphere dim → Vec ambient)
      (diff : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec ambient) field (chart.symm site)) :
      fderiv ℝ (field ∘ chart.symm) site before = mfderiv (𝓡 dim) 𝓘(ℝ, Vec ambient) field (chart.symm site) velocity := by
    have eqn := DFunLike.congr_fun (mfderiv_comp site diff chartDiff) before
    rw [mfderiv_eq_fderiv] at eqn
    exact eqn.trans (congrArg (mfderiv (𝓡 dim) 𝓘(ℝ, Vec ambient) field (chart.symm site)) eqBefore)
  rwa [chain left leftAt, chain right rightAt] at estimate

private def speed {dim ambient : ℕ} (field : Sphere dim → Vec ambient) (point : TangentBundle (𝓡 dim) (Sphere dim)) :=
  length (mfderiv (𝓡 dim) 𝓘(ℝ, Vec ambient) field point.1 point.2)

private theorem speed_continuous {dim ambient : ℕ} (field : Sphere dim → Vec ambient)
    (smooth : ContMDiff (𝓡 dim) 𝓘(ℝ, Vec ambient) 1 field) : Continuous (speed field) :=
  ((contMDiff_snd_tangentBundle_modelSpace (I := 𝓘(ℝ, Vec ambient)) (H := Vec ambient) (n := 1)).continuous.comp
    (smooth.continuous_tangentMap le_rfl)).norm

private theorem dense_le {base total : Type*} [TopologicalSpace base] [TopologicalSpace total]
    {regular : Set base} {projection : total → base} {left right : total → ℝ}
    (dense : Dense regular) (openMap : IsOpenMap projection) (lc : Continuous left) (rc : Continuous right)
    (le : ∀ pt : total, projection pt ∈ regular → left pt ≤ right pt) (pt : total) : left pt ≤ right pt :=
  closure_minimal (show projection ⁻¹' regular ⊆ {x | left x ≤ right x} from fun x h => le x h)
    (isClosed_le lc rc) (dense.preimage openMap pt)

theorem extend_dense {dim ambient : ℕ} {left right : Sphere dim → Vec ambient} {bound : ℝ}
    (leftSmooth : ContMDiff (𝓡 dim) 𝓘(ℝ, Vec ambient) 1 left)
    (rightSmooth : ContMDiff (𝓡 dim) 𝓘(ℝ, Vec ambient) 1 right)
    {regular : Set (Sphere dim)} (dense : Dense regular)
    (estimate : ∀ foot ∈ regular, ∀ velocity, length (mfderiv (𝓡 dim) 𝓘(ℝ, Vec ambient) left foot velocity) ≤
      bound * length (mfderiv (𝓡 dim) 𝓘(ℝ, Vec ambient) right foot velocity))
    (foot : Sphere dim) (velocity : TangentSpace (𝓡 dim) foot) :
    length (mfderiv (𝓡 dim) 𝓘(ℝ, Vec ambient) left foot velocity) ≤
      bound * length (mfderiv (𝓡 dim) 𝓘(ℝ, Vec ambient) right foot velocity) := by
  exact dense_le (total := TangentBundle (𝓡 dim) (Sphere dim)) (projection := fun z => z.1)
    (left := speed left) (right := fun z => bound * speed right z) dense
    (FiberBundle.isOpenMap_proj (Vec dim) (fun p : Sphere dim => TangentSpace (𝓡 dim) p))
    (speed_continuous left leftSmooth) (continuous_const.mul (speed_continuous right rightSmooth))
    (fun z member => estimate z.1 member z.2) ⟨foot, velocity⟩

def signedRegular : Set (ℝ × ℝ) := Ioo 0 (Real.pi / 2) ×ˢ
  (Ioo (-(Real.pi / 6)) 0 ∪ Ioo 0 (Real.pi / 6))

theorem box_in_closure : box ⊆ closure signedRegular := by
  have pos : (0 : ℝ) < Real.pi / 6 := by positivity
  rw [signedRegular, closure_prod_eq, closure_union, closure_Ioo (by positivity : (0 : ℝ) < Real.pi / 2).ne,
    closure_Ioo (neg_lt_zero.mpr pos).ne, closure_Ioo pos.ne]
  intro pair member
  refine ⟨member.1, ?_⟩
  rcases le_total pair.2 0 with neg | pos
  · exact Or.inl ⟨member.2.1, neg⟩
  · exact Or.inr ⟨pos, member.2.2⟩

def footAt {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) (pair : ℝ × ℝ) : Sphere (dim + 4) :=
  ⟨source rotation axis (reference pair), mem_sphere_zero_iff_norm.mpr (source_norm rotation unit pair)⟩

theorem footAt_continuous {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) :
    Continuous (footAt rotation axis unit) := by
  apply Continuous.subtype_mk
  unfold source block
  apply (split dim 5).symm.continuous.comp
  apply (WithLp.prod_continuous_toLp 2 _ _).comp
  apply Continuous.prodMk
  · change Continuous (fun pair : ℝ × ℝ => Real.cos pair.1 • axis)
    fun_prop
  · apply frame.symm.continuous.comp
    apply Continuous.subtype_mk
    change Continuous (fun pair : ℝ × ℝ => rotation.val * (frame _).val * rotation.valᵀ)
    apply Continuous.mul _ continuous_const
    apply Continuous.mul continuous_const
    apply (continuous_subtype_val.comp frame.continuous).comp
    apply ContDiff.continuous (n := 1) (𝕜 := ℝ)
    apply contDiff_euclidean.mpr
    intro index
    fin_cases index <;> simp [reference] <;> fun_prop

theorem dense_samples (coverage : Spec.cartan_folded_base_source_coverage) {dim : ℕ} (positive : 0 < dim) :
    Dense {foot : Sphere (dim + 4) | ∃ rotation axis unit pair, pair ∈ signedRegular ∧ foot = footAt rotation axis unit pair} := by
  intro foot
  obtain ⟨beta, hb, label, hl, rotation, axis, unit, same⟩ := coverage dim positive foot
  have equal : foot = footAt rotation axis unit (beta,label) := Subtype.ext same
  rw [equal]
  refine closure_mono ?_ (mem_closure_image (footAt_continuous rotation axis unit).continuousAt
    (box_in_closure (show (beta,label) ∈ box from ⟨hb, hl⟩)))
  rintro _ ⟨pair, hi, rfl⟩
  exact ⟨rotation, axis, unit, pair, hi, rfl⟩

end Cartan.FoldedShapeSphereClosure

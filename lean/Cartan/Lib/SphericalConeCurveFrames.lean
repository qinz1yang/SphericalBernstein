import Cartan.Lib.SphericalMinimalCurveFrame

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace

namespace Cartan.SphericalConeCurveFrames

open Round SphericalMinimalCurveFrame

def cone {amb : ℕ} (surface : Set (Vec amb)) : Set (Vec amb) :=
  {value | ∃ point ∈ surface, ∃ radius : ℝ, 0 < radius ∧ radius • point = value}

def FlatFrame (dim : ℕ) (surface : Set (Vec (dim+1))) (point : Vec (dim+1)) : Prop :=
  ∃ (normal : Vec (dim+1)) (speed bend : Fin dim → Vec (dim+1)), ‖normal‖ = 1 ∧ Orthonormal ℝ speed ∧
    (∀ index, SurfaceCurveJet surface point (speed index) (bend index)) ∧ (∀ index, inner ℝ (speed index) normal = 0) ∧
    (∑ index, inner ℝ (bend index) normal) = 0

theorem cone_closure {amb : ℕ} {sample surface : Set (Vec amb)} (dense : surface ⊆ closure sample) : cone surface ⊆ closure (cone sample) := by
  rintro _ ⟨point, member, radius, pos, rfl⟩
  have subset : (fun value : Vec amb => radius • value) '' sample ⊆ cone sample := by
    rintro _ ⟨value, h, rfl⟩; exact ⟨value, h, radius, pos, rfl⟩
  have cont : Continuous (fun value : Vec amb => radius • value) := continuous_const_smul radius
  have near := image_closure_subset_closure_image (s := sample) cont
  exact closure_mono subset (near (mem_image_of_mem (fun value : Vec amb => radius • value) (dense member)))

theorem cone_frame {dim : ℕ} {surface : Set (Vec (dim+2))} (unit : ∀ value ∈ surface, ‖value‖ = 1)
    {point : Vec (dim+2)} (member : point ∈ surface) (given : HasFrame dim surface point) {radius : ℝ} (pos : 0 < radius) :
    FlatFrame (dim+1) (cone surface) (radius • point) := by
  obtain ⟨normal, speed, bend, normalUnit, radial, orth, jets, tangent, trace⟩ := given
  have pointUnit := unit point member
  have perp (index) : inner ℝ point (speed index) = 0 := by
    obtain ⟨curve, curveJet, near⟩ := jets index
    have constant : (fun step => inner ℝ (curve step) (curve step)) =ᶠ[𝓝 0] fun _ => (1 : ℝ) :=
      near.mono (fun step inside => by simp [unit _ inside])
    have der := (curveJet.velocity.inner ℝ curveJet.velocity).congr_of_eventuallyEq constant.symm
    have identity := der.unique (hasDerivAt_const (0 : ℝ) 1)
    rw [curveJet.at_zero, real_inner_comm (speed index) point] at identity
    rw [real_inner_comm]; linarith
  let directions := Fin.cons (α := fun _ : Fin (dim+1) => Vec (dim+2)) point speed
  let bends := Fin.cons (α := fun _ : Fin (dim+1) => Vec (dim+2)) 0 (fun index => radius⁻¹ • bend index)
  have on : Orthonormal ℝ directions := by
    apply orthonormal_iff_ite.mpr
    intro row col
    refine Fin.cases ?_ (fun first => ?_) row <;> refine Fin.cases ?_ (fun last => ?_) col
    · simp [directions, pointUnit]
    · simp [directions, perp, Ne.symm (Fin.succ_ne_zero last)]
    · simp [directions]; rw [real_inner_comm]; exact perp first
    · simpa [directions] using orthonormal_iff_ite.mp orth first last
  refine ⟨normal, directions, bends, normalUnit, on, ?_, Fin.forall_fin_succ.mpr ⟨radial, tangent⟩, ?_⟩
  · refine Fin.forall_fin_succ.mpr ⟨?_, fun index => ?_⟩
    · refine ⟨fun step => radius • point + step • point, CurveJet.line _ _, ?_⟩
      have positive : ∀ᶠ step : ℝ in 𝓝 0, 0 < radius + step := (continuous_const.add continuous_id).continuousAt.eventually_const_lt (by simpa using pos)
      exact positive.mono fun step hs => ⟨point, member, radius + step, hs, add_smul ..⟩
    · obtain ⟨curve, jet, near⟩ := jets index
      let scale := radius • ContinuousLinearMap.id ℝ (Vec (dim+2))
      have scaled := (jet.reparam radius⁻¹).map scale
      refine ⟨fun step => radius • curve (radius⁻¹ * step), ?_, ?_⟩
      · simpa [directions, bends, scale, smul_smul, pos.ne', ← mul_assoc] using scaled
      · have limit : Tendsto (fun step : ℝ => radius⁻¹ * step) (𝓝 0) (𝓝 0) := by
          simpa only [mul_zero] using (continuous_const_mul radius⁻¹).tendsto (0 : ℝ)
        exact (limit.eventually near).mono fun step belongs => ⟨_, belongs, radius, pos, rfl⟩
  · simp [bends, Fin.sum_univ_succ, real_inner_smul_left, ← Finset.mul_sum, trace]

end Cartan.SphericalConeCurveFrames

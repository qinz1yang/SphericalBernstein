import Cartan.Lib.PhysicalBaseIntrinsicTravel
import Cartan.Lib.FoldedNormalSectionEstimate

noncomputable section

open Set Manifold Metric Filter
open scoped ContDiff Manifold InnerProductSpace Topology Matrix.Norms.Frobenius

namespace Cartan.PhysicalOrderedStereoChart

open PhysicalSectionRealization PhysicalTubeTransfer PhysicalSectionDistanceSupport PhysicalGraphPlacement

abbrev Plane := ℝ × ℝ

def radiusSq (v : Plane) := v.1 ^ 2 + v.2 ^ 2

theorem denominator_pos (v : Plane) : 0 < 1 + radiusSq v := by
  dsimp [radiusSq]; positivity

def raw (dim : ℕ) [NeZero dim] (v : Plane) : Vec (dim + 5) :=
  Round.join (((1 - radiusSq v) / (1 + radiusSq v)) • sectionAxis dim)
    !₂[2 * v.1 / (1 + radiusSq v), 2 * v.2 / (1 + radiusSq v), 0, 0, 0]

theorem raw_unit (dim : ℕ) [NeZero dim] (v : Plane) : ‖raw dim v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← (split dim 5).norm_map, raw, Polar.split_join_vectors, WithLp.prod_norm_sq_eq_of_L2]
  change ‖((1 - radiusSq v) / (1 + radiusSq v)) • sectionAxis dim‖ ^ 2 +
    ‖(!₂[2 * v.1 / (1 + radiusSq v), 2 * v.2 / (1 + radiusSq v), 0, 0, 0] : Vec 5)‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, sectionAxis_unit, mul_one, sq_abs]
  norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  field_simp [(denominator_pos v).ne']
  dsimp [radiusSq]; ring

def foot (dim : ℕ) [NeZero dim] (v : Plane) : Sphere (dim + 4) :=
  ⟨raw dim v, mem_sphere_zero_iff_norm.mpr (raw_unit dim v)⟩

theorem foot_smooth (dim : ℕ) [NeZero dim] : ContMDiff 𝓘(ℝ,Plane) (𝓡 (dim+4)) 4 (foot dim) := by
  apply ContMDiff.codRestrict_sphere
  apply ContDiff.contMDiff
  apply contDiff_euclidean.mpr
  intro index
  refine Fin.addCases (m := dim) (n := 5) (fun idx => ?_) (fun idx => ?_) index
  · simp [raw, Round.join, radiusSq]; fun_prop (disch := intros; positivity)
  · fin_cases idx <;> simp [raw, Round.join, radiusSq] <;> fun_prop (disch := intros; positivity)

def recover (dim : ℕ) [NeZero dim] (p : Vec (dim+5)) : Plane :=
  (p (Fin.natAdd dim 0) / (1 + p (Fin.castAdd 5 (0 : Fin dim))),
   p (Fin.natAdd dim 1) / (1 + p (Fin.castAdd 5 (0 : Fin dim))))

private theorem sum_ne (v : Plane) : 1 + (1 - radiusSq v)/(1 + radiusSq v) ≠ 0 := by
  have nz := (denominator_pos v).ne'
  intro zero
  field_simp [nz] at zero
  linarith

theorem recover_raw (dim : ℕ) [NeZero dim] (v : Plane) : recover dim (raw dim v) = v := by
  ext <;> simp [recover, raw, Round.join, sectionAxis] <;>
    field_simp [(denominator_pos v).ne', sum_ne v] <;> ring

theorem foot_rank (dim : ℕ) [NeZero dim] (v : Plane) :
    Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡 (dim+4)) (foot dim) v) := by
  let back := fun p : Sphere (dim+4) => recover dim p.val
  have nz : 1 + (raw dim v) (Fin.castAdd 5 (0 : Fin dim)) ≠ 0 := by simpa [raw, Round.join, sectionAxis] using sum_ne v
  have diff : DifferentiableAt ℝ (recover dim) (raw dim v) := by unfold recover; fun_prop (disch := assumption)
  have recDiff : MDifferentiableAt (𝓡 (dim+4)) 𝓘(ℝ,Plane) back (foot dim v) :=
    diff.mdifferentiableAt.comp (foot dim v) ((contMDiff_coe_sphere (n := dim+4) (E := Vec (dim+5)) (m := (1 : ℕ∞ω))).mdifferentiable one_ne_zero _)
  have chain := mfderiv_comp v recDiff ((foot_smooth dim).mdifferentiable (by norm_num) v)
  have comp : back ∘ foot dim = id := funext (recover_raw dim)
  rw [comp, mfderiv_id] at chain
  intro first second eq
  have h := DFunLike.congr_fun chain first
  have g := DFunLike.congr_fun chain second
  change first = mfderiv (𝓡 (dim+4)) 𝓘(ℝ,Plane) back _ (mfderiv 𝓘(ℝ,Plane) (𝓡 (dim+4)) (foot dim) v first) at h
  rw [eq] at h
  exact h.trans g.symm

def chartCoord (pair : Plane) : Plane :=
  (Real.sin pair.1 * Real.cos pair.2 / (1 + Real.cos pair.1),
   Real.sin pair.1 * Real.sin pair.2 / (1 + Real.cos pair.1))

theorem cos_denom {pair : Plane} (hm : pair ∈ domain) : 0 < 1 + Real.cos pair.1 := by
  have low : -(Real.pi/2) ≤ pair.1 := by linarith [hm.1.1, Real.pi_pos]
  linarith [Real.cos_nonneg_of_mem_Icc (show pair.1 ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨low,hm.1.2⟩)]

theorem coord_smooth {pair : Plane} (hm : pair ∈ domain) : ContDiffAt ℝ 4 chartCoord pair := by
  unfold chartCoord; fun_prop (disch := exact (cos_denom hm).ne')

theorem foot_coord (dim : ℕ) [NeZero dim] {pair : Plane} (hm : pair ∈ domain) :
    foot dim (chartCoord pair) = sourceFoot dim pair := by
  have den := (cos_denom hm).ne'
  have tr := Real.sin_sq_add_cos_sq pair.1
  have angle := Real.sin_sq_add_cos_sq pair.2
  have ratio : radiusSq (chartCoord pair) = (1 - Real.cos pair.1) / (1 + Real.cos pair.1) := by
    dsimp [radiusSq, chartCoord]
    field_simp [den]
    linear_combination Real.sin pair.1 ^ 2 * angle + tr
  have newDen : 1 + radiusSq (chartCoord pair) = 2 / (1 + Real.cos pair.1) := by rw [ratio]; field_simp; ring
  apply Subtype.ext
  change raw dim (chartCoord pair) = _
  rw [raw, show (sourceFoot dim pair).val = _ from source_identity dim pair.1 pair.2, newDen, ratio]
  congr 2
  · congr 1
    field_simp [den]; ring
  · ext idx; fin_cases idx <;> simp [chartCoord] <;> field_simp [den] <;> ring

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {base : Parametrization dim} {normal : AmbientField dim}

def pos (base : Parametrization dim) (v : Plane) := (base (foot dim v)).val
def nor (base : Parametrization dim) (normal : AmbientField dim) (v : Plane) := normal (pos base v)

theorem smooth_maps (frame : BaseFrame dim center base normal) :
    ContDiff ℝ 4 (pos base) ∧ ContDiff ℝ 4 (nor base normal) := by
  have reg := FoldedNormalSectionSamples.ambient_smooth frame.toNormalEmbedding
  exact ⟨contMDiff_iff_contDiff.mp (reg.1.comp (foot_smooth dim)), contMDiff_iff_contDiff.mp (reg.2.comp (foot_smooth dim))⟩

theorem pos_injective (frame : BaseFrame dim center base normal) : Function.Injective (pos base) := by
  intro left right eq
  have hf := frame.embedded.isEmbedding.injective (Subtype.ext eq : base (foot dim left) = base (foot dim right))
  exact (recover_raw dim left).symm.trans ((congrArg (fun p : Sphere (dim+4) => recover dim p.val) hf).trans (recover_raw dim right))

theorem chart_differential (frame : BaseFrame dim center base normal) (v : Plane) :
    Function.Injective (fderiv ℝ (pos base) v) ∧ ∀ vel, ⟪nor base normal v, fderiv ℝ (pos base) v vel⟫_ℝ = 0 := by
  let p := foot dim v
  let point := fun f : Sphere (dim+4) => (base f).val
  have baseDiff := frame.embedded.contMDiff.mdifferentiable (by simp) p
  have inc := (contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6)) (m := (1 : ℕ∞ω))).mdifferentiable one_ne_zero (base p)
  have chain := mfderiv_comp v (inc.comp p baseDiff) ((foot_smooth dim).mdifferentiable (by norm_num) v)
  rw [mfderiv_eq_fderiv] at chain
  change fderiv ℝ (pos base) v = (mfderiv (𝓡 (dim+4)) 𝓘(ℝ,Vec (dim+6)) point p).comp _ at chain
  rw [chain]
  refine ⟨?_, fun vel => frame.perpendicular p _⟩
  have formula := mfderiv_comp p inc baseDiff
  change mfderiv (𝓡 (dim+4)) 𝓘(ℝ,Vec (dim+6)) point p = _ at formula
  rw [formula]
  exact ((injective_mvfderiv_subtypeVal_sphere (n := dim+5) (base p)).comp (frame.embedded.isImmersion.mfderiv_injective (by simp) p)).comp (foot_rank dim v)

abbrev lift (dim : ℕ) [NeZero dim] := place 1 (sectionAxis dim) (sectionAxis_unit dim)

theorem chart_samples (frame : BaseFrame dim center base normal) {pair : Plane} (hm : pair ∈ domain) :
    pos base (chartCoord pair) = lift dim (frameAt center pair).1 ∧
    nor base normal (chartCoord pair) = lift dim (frameAt center pair).2 := by
  simp only [nor, pos, foot_coord dim hm]
  exact ⟨frame.pointSamples _ hm.1 _ hm.2 1 _ (sectionAxis_unit dim) _ rfl,
    frame.normalSamples _ hm.1 _ hm.2 1 _ (sectionAxis_unit dim) _ rfl⟩

end Cartan.PhysicalOrderedStereoChart

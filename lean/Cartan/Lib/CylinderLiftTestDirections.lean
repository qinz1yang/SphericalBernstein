import Cartan.Lib.CylinderLiftCurveJets

noncomputable section

open Filter Topology Set Submodule
open scoped ContDiff InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round

variable {dim : ℕ} {point : Space 7} {direction : Space dim} {domain : Set (Space 7)} {equation : Space 7 → ℝ}

theorem horizontal_test_direction {patch : Patch 5 7} (hp : point ∈ levels domain equation)
    (hop : IsOpen domain) (hs : ContDiffOn ℝ smoothOrder equation domain) (hd : ‖direction‖ = 1)
    (hat : patch.At (levels domain equation) point) (source : Space 5) :
    let vel := fderiv ℝ patch.chart patch.base source
    let acc := fderiv ℝ (fderiv ℝ patch.chart) patch.base source source
    let normal := productGradient equation point
    ⟪horizontal vel, horizontal point⟫_ℝ = 0 ∧ ⟪vel, normal⟫_ℝ = 0 ∧
      ∃ bend, SurfaceCurveJet (liftedLevel dim domain equation) (liftAt point direction) (transport point direction vel) bend ∧
        ⟪bend, transport point direction normal⟫_ℝ = (warp (axial point))⁻¹ *
          (⟪acc, normal⟫_ℝ + Real.tanh (axial point) * axial normal * ⟪vel, vel⟫_ℝ) := by
  let path := fun step : ℝ => patch.chart (patch.base + step • source)
  let vel := fderiv ℝ patch.chart patch.base source
  let acc := fderiv ℝ (fderiv ℝ patch.chart) patch.base source source
  have jet : CurveJet path point vel acc := by
    simpa only [path, vel, acc, Function.comp_def, hat.1, map_zero, add_zero] using (CurveJet.line patch.base source).comp hat.smoothAt
  have ht : Tendsto (fun step : ℝ => patch.base + step • source) (𝓝 0) (𝓝 patch.base) := by
    simpa using (CurveJet.line patch.base source).velocity.continuousAt.tendsto
  have hmem : ∀ᶠ step in 𝓝 0, path step ∈ levels domain equation := ht.eventually hat.locally_mem
  have angle : CurveJet (fun step => horizontal (path step)) (horizontal point) (horizontal vel) (horizontal acc) := jet.map horizontalCLM
  obtain ⟨hv, ha⟩ := angle.sphere_constraints (hmem.mono fun _ h => h.2.2.1)
  have eqJet := jet.comp (hs.contDiffAt (hop.mem_nhds hp.1))
  have heq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] equation ∘ path := hmem.mono fun _ h => h.2.2.2.symm
  have hvn := productGradient_orthogonal equation hv ((eqJet.congr heq).velocity.unique (hasDerivAt_const 0 (0 : ℝ)))
  refine ⟨hv, hvn, ?_⟩
  have actual : SurfaceCurveJet (liftedLevel dim domain equation) (liftAt point direction)
      (warp (axial point) • transport point direction vel) (horizontalBend point vel acc direction) :=
    ⟨_, horizontalLiftJet jet direction, hmem.mono fun step h => ⟨path step, h, direction, hd, rfl⟩⟩
  have hn := (warp_pos (axial point)).ne'
  refine ⟨((warp (axial point))⁻¹ * (warp (axial point))⁻¹) • horizontalBend point vel acc direction, ?_, ?_⟩
  · simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using actual.reparam (warp (axial point))⁻¹
  · rw [real_inner_smul_left, horizontalBend_pair hp.2.2.1 hd (productGradient_radial equation hp.2.2.1) hv ha hvn]
    field_simp <;> rfl

def greatCircle (direction fiber : Space dim) (step : ℝ) := Real.cos step • direction + Real.sin step • fiber

theorem greatCircle_jet (direction fiber : Space dim) : CurveJet (greatCircle direction fiber) direction fiber (-direction) := by
  have hcos : CurveJet Real.cos 1 0 (-1) := by
    refine ⟨Real.cos_zero, fun step => -Real.sin step, by simp, Eventually.of_forall Real.hasDerivAt_cos, ?_⟩
    simpa [Pi.neg_def] using (Real.hasDerivAt_sin 0).neg
  have hsin : CurveJet Real.sin 0 1 0 := by
    exact ⟨Real.sin_zero, Real.cos, Real.cos_zero, Eventually.of_forall Real.hasDerivAt_sin, by simpa using Real.hasDerivAt_cos 0⟩
  unfold greatCircle
  simpa only [Pi.add_def, one_smul, zero_smul, neg_smul, add_zero, zero_add] using
    (fixedVectorJet hcos direction).add (fixedVectorJet hsin fiber)

theorem greatCircle_norm {fiber : Space dim} (hd : ‖direction‖ = 1) (hf : ‖fiber‖ = 1)
    (ht : ⟪fiber, direction⟫_ℝ = 0) (step : ℝ) : ‖greatCircle direction fiber step‖ = 1 := by
  have h : ⟪greatCircle direction fiber step, greatCircle direction fiber step⟫_ℝ = 1 := by
    unfold greatCircle
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm fiber direction, ht, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hf, hd, sq_abs, one_pow, mul_one, mul_zero, add_zero, zero_add]
    nlinarith [Real.sin_sq_add_cos_sq step]
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (greatCircle direction fiber step)]

theorem fiber_test_direction (hp : point ∈ levels domain equation) (hd : ‖direction‖ = 1)
    {fiber : Space dim} (hf : ‖fiber‖ = 1) (ht : ⟪fiber, direction⟫_ℝ = 0) (normal : Space 7) :
    ∃ bend, SurfaceCurveJet (liftedLevel dim domain equation) (liftAt point direction) (join fiber (0 : Space 6)) bend ∧
      ⟪bend, transport point direction normal⟫_ℝ = -(warp (axial point) / Real.tanh (axial point)) * axial normal := by
  let height := Real.tanh (axial point)
  let scale := warp (axial point)
  have hz : height ≠ 0 := (tanh_pos_of_time hp.2.1).ne'
  let scaleMap : Space dim →L[ℝ] Space dim := height • ContinuousLinearMap.id ℝ (Space dim)
  have hj := join_jet ((greatCircle_jet direction fiber).map scaleMap) (CurveJet.const (scale • horizontal point))
  have actual : SurfaceCurveJet (liftedLevel dim domain equation) (liftAt point direction)
      (join (height • fiber) (0 : Space 6)) (join (height • -direction) (0 : Space 6)) :=
    ⟨_, hj, Eventually.of_forall fun step => ⟨point, hp, greatCircle direction fiber step, greatCircle_norm hd hf ht step, rfl⟩⟩
  refine ⟨(height⁻¹ * height⁻¹) • join (height • -direction) (0 : Space 6), ?_, ?_⟩
  · simpa only [smul_join, smul_smul, inv_mul_cancel₀ hz, one_smul, smul_zero] using actual.reparam height⁻¹
  · rw [real_inner_smul_left, transport, join_inner]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_neg_left, real_inner_self_eq_norm_sq, hd,
      inner_zero_left, add_zero, one_pow, mul_one, mul_neg, neg_mul]
    change -(height⁻¹ * height⁻¹ * (scale * axial normal * height)) = -(scale / height * axial normal)
    field_simp

theorem fiber_orthonormal_frame (hdim : 1 ≤ dim) (hd : ‖direction‖ = 1) :
    ∃ frame : Fin (dim - 1) → Space dim, Orthonormal ℝ frame ∧ ∀ index, ⟪frame index, direction⟫_ℝ = 0 := by
  have hn : direction ≠ 0 := by intro he; simp [he] at hd
  let tangent := (ℝ ∙ direction)ᗮ
  have rank : Module.finrank ℝ tangent = dim - 1 := by
    apply finrank_add_finrank_orthogonal'
    rw [finrank_span_singleton hn, finrank_euclideanSpace_fin]
    omega
  let basis := (stdOrthonormalBasis ℝ tangent).reindex (finCongr rank)
  exact ⟨fun index => (basis index : Space dim), orthonormal_iff_ite.mpr fun row col => basis.inner_eq_ite row col,
    fun index => mem_orthogonal_singleton_iff_inner_left.mp (basis index).property⟩

end Cartan.Cylinder

import Cartan.Lib.PhysicalTubeTransfer
import Cartan.Lib.NormalTubeLocal

noncomputable section

open Set Filter Topology Manifold Metric
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.TransverseRayFrame

open PhysicalTubeTransfer PhysicalSignedTube Round

local instance dimensionFact (dim : ℕ) : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) := ⟨by simp⟩

variable {dim : ℕ} {param : Parametrization dim} {normal : AmbientField dim} {mp np : WithTop ℕ∞}

abbrev position (param : Parametrization dim) (foot : Sphere (dim + 4)) := (param foot).val
abbrev field (param : Parametrization dim) (normal : AmbientField dim) (foot : Sphere (dim + 4)) := normal (param foot).val

theorem frame (emb : NormalEmbedding mp np param normal) (foot : Sphere (dim + 4)) :
    ‖position param foot‖ = 1 ∧ ‖field param normal foot‖ = 1 ∧ ⟪position param foot, field param normal foot⟫_ℝ = 0 :=
  ⟨mem_sphere_zero_iff_norm.mp (param foot).property, emb.unit _ ⟨_, mem_range_self foot, rfl⟩⟩

def sphereRay (emb : NormalEmbedding mp np param normal) (pair : Sphere (dim + 4) × ℝ) : Sphere (dim + 5) :=
  ⟨rayMap param normal pair, mem_sphere_zero_iff_norm.mpr <|
    NormalTube.norm_normalPoint (frame emb pair.1).1 (frame emb pair.1).2.1 (frame emb pair.1).2.2 pair.2⟩

theorem positionSmooth (emb : NormalEmbedding mp np param normal) :
    ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) mp (position param) :=
  contMDiff_coe_sphere.comp emb.embedded.contMDiff

theorem sphereRaySmooth (emb : NormalEmbedding mp np param normal) {order : WithTop ℕ∞}
    (mapLe : order ≤ mp) (normalLe : order ≤ np) :
    ContMDiff ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) (𝓡 (dim + 5)) order (sphereRay emb) := by
  have raw : ContMDiff ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec (dim + 6)) order (rayMap param normal) :=
    ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul (((positionSmooth emb).of_le mapLe).comp contMDiff_fst)).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul ((emb.smoothNormal.of_le normalLe).comp contMDiff_fst))
  exact raw.codRestrict_sphere (fun pair => (sphereRay emb pair).property)

section Curve

variable {model chart source target : Type*} [NormedAddCommGroup model] [NormedSpace ℝ model]
  [TopologicalSpace chart] [TopologicalSpace source] [ChartedSpace chart source]
  {src : ModelWithCorners ℝ model chart} [NormedAddCommGroup target] [NormedSpace ℝ target]

theorem curve_derivative {curve : ℝ → source} {time : ℝ} {value : source → target}
    (dc : MDifferentiableAt 𝓘(ℝ, ℝ) src curve time) (dv : MDifferentiableAt src 𝓘(ℝ, target) value (curve time)) :
    HasDerivAt (value ∘ curve) (mfderiv src 𝓘(ℝ, target) value (curve time) (mfderiv 𝓘(ℝ, ℝ) src curve time 1)) time := by
  let linear : ℝ →L[ℝ] target := (mfderiv src 𝓘(ℝ, target) value (curve time)).comp (mfderiv 𝓘(ℝ, ℝ) src curve time)
  have hd : HasFDerivAt (value ∘ curve) linear time :=
    hasMFDerivAt_iff_hasFDerivAt.mp (dv.hasMFDerivAt.comp time dc.hasMFDerivAt)
  exact (show HasDerivAt (value ∘ curve) (linear 1) time from hd.hasDerivAt)

theorem realize [src.Boundaryless] [IsManifold src 1 source] (point : source) (velocity : TangentSpace src point) :
    ∃ curve : ℝ → source, curve 0 = point ∧ MDifferentiableAt 𝓘(ℝ, ℝ) src curve 0 ∧
      mfderiv 𝓘(ℝ, ℝ) src curve 0 1 = velocity := by
  let chart := extChartAt src point
  change model at velocity
  let line : ℝ → model := fun time => chart point + time • velocity
  have center : line 0 = chart point := by simp [line]
  have dline : HasDerivAt line velocity 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const (velocity : model)).const_add (chart point)
  have dsym : MDifferentiableAt 𝓘(ℝ, model) src chart.symm (line 0) := by
    rw [center]
    exact (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target point)).mdifferentiableAt
      (by rw [src.range_eq_univ]; exact univ_mem)
  have eqsym : mfderiv 𝓘(ℝ, model) src chart.symm (line 0) = ContinuousLinearMap.id ℝ model := by
    rw [center]
    simpa only [chart, src.range_eq_univ, mfderivWithin_univ] using! mfderivWithin_range_extChartAt_symm (I := src) (x := point)
  have dl := hasMFDerivAt_iff_hasFDerivAt.mpr dline.hasFDerivAt
  refine ⟨chart.symm ∘ line, ?_, dsym.comp 0 dl.mdifferentiableAt, ?_⟩
  · rw [Function.comp_apply, center, chart.left_inv (mem_extChartAt_source point)]
  · rw [mfderiv_comp 0 dsym dl.mdifferentiableAt, eqsym, dl.mfderiv]
    change (1 : ℝ) • velocity = velocity
    exact one_smul _ _

end Curve

theorem frame_along (emb : NormalEmbedding mp np param normal) (mapNe : mp ≠ 0) (normalNe : np ≠ 0)
    {curve : ℝ → Sphere (dim + 4)} {time : ℝ} (diff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (dim + 4)) curve time) :
    let pos := position param ∘ curve
    let nor := field param normal ∘ curve
    let dp := deriv pos time
    let dn := deriv nor time
    HasDerivAt pos dp time ∧ HasDerivAt nor dn time ∧ ⟪pos time, dp⟫_ℝ = 0 ∧
      ⟪pos time, dn⟫_ℝ = 0 ∧ ⟪nor time, dp⟫_ℝ = 0 ∧ ⟪nor time, dn⟫_ℝ = 0 := by
  dsimp only
  let pos := position param ∘ curve
  let nor := field param normal ∘ curve
  have dp := curve_derivative diff ((positionSmooth emb).mdifferentiableAt mapNe)
  have dn := curve_derivative diff (emb.smoothNormal.mdifferentiableAt normalNe)
  have hp : HasDerivAt pos (deriv pos time) time := dp.differentiableAt.hasDerivAt
  have hn : HasDerivAt nor (deriv nor time) time := dn.differentiableAt.hasDerivAt
  have perp : ⟪nor time, deriv pos time⟫_ℝ = 0 := by rw [show deriv pos time = _ from dp.deriv]; exact emb.perpendicular _ _
  have derivative_const {fn : ℝ → ℝ} {rate val : ℝ} (hd : HasDerivAt fn rate time) (he : ∀ t, fn t = val) : rate = 0 :=
    hd.unique ((hasDerivAt_const time val).congr_of_eventuallyEq (Eventually.of_forall he))
  have pp := derivative_const (hp.inner ℝ hp) (val := 1) (fun t => by simp [pos, real_inner_self_eq_norm_sq, (frame emb (curve t)).1])
  have nn := derivative_const (hn.inner ℝ hn) (val := 1) (fun t => by simp [nor, real_inner_self_eq_norm_sq, (frame emb (curve t)).2.1])
  have pn := derivative_const (hp.inner ℝ hn) (val := 0) (fun t => (frame emb (curve t)).2.2)
  rw [real_inner_comm (pos time) (deriv pos time)] at pp
  rw [real_inner_comm (nor time) (deriv nor time)] at nn
  rw [real_inner_comm (nor time) (deriv pos time), perp] at pn
  exact ⟨hp, hn, (show ⟪pos time, deriv pos time⟫_ℝ = 0 by linarith),
    (show ⟪pos time, deriv nor time⟫_ℝ = 0 by linarith), perp, (show ⟪nor time, deriv nor time⟫_ℝ = 0 by linarith)⟩

theorem shape_along {curve : ℝ → Sphere (dim + 4)} {time bound : ℝ} (emb : NormalEmbedding mp np param normal)
    (mapNe : mp ≠ 0) (normalNe : np ≠ 0) (shape : ShapeBound param normal bound)
    (diff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (dim + 4)) curve time) :
    ‖deriv (field param normal ∘ curve) time‖ ≤ bound * ‖deriv (position param ∘ curve) time‖ := by
  rw [(curve_derivative diff (emb.smoothNormal.mdifferentiableAt normalNe)).deriv,
    (curve_derivative diff ((positionSmooth emb).mdifferentiableAt mapNe)).deriv]
  exact shape _ _

end Cartan.TransverseRayFrame

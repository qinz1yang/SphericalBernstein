import Cartan.Lib.SignedGraphResidualReadout
import Cartan.Lib.NormalGraphTraceTransport
import Cartan.Lib.RoundIsometricPatchTrace
import Cartan.Lib.RoundPatchCurveTrace
import Cartan.Lib.PolarActionLinearIsometry

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.SignedGraphReadingTransport

open Round SignedGraphResidualReadout NormalGraphTraceTransport FoldedGateNormalChart

theorem graph_reg {dim amb : ℕ} {chart normals : Vec dim → Vec amb} {height : Vec dim → ℝ} {base : Vec dim}
    (reg : ContDiffAt ℝ 2 chart base) (normalReg : ContDiffAt ℝ 2 normals base) (heightReg : ContDiffAt ℝ 2 height base) :
    ContDiffAt ℝ 2 (graphChart chart normals height) base :=
  (heightReg.cos.smul reg).add (heightReg.sin.smul normalReg)

variable {dim : ℕ} {surface : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)}
  {force height : Vec (dim+6) → ℝ} {point : Vec (dim+6)}

theorem reading_agrees (hyp : SignedHypersurface dim surface normal) {source target : Patch (dim+4) (dim+6)}
    (hs : source.At (inSpace surface) point) (ht : target.At (inSpace surface) point)
    (heightReg : ContDiffAt ℝ 2 height point) (clock : ℝ)
    (rank : Function.Injective (fderiv ℝ (graphChart source.chart (normal ∘ source.chart) (height ∘ source.chart)) source.base)) :
    reading target normal force clock height = reading source normal force clock height := by
  obtain ⟨dom, sourceMem, sourceParam⟩ := hs.2
  obtain ⟨dom', targetMem, targetParam⟩ := ht.2
  have sphere : ∀ x ∈ inSpace surface, ‖x‖ = 1 := fun _ ⟨site, _, eq⟩ => eq ▸ mem_sphere_zero_iff_norm.mp site.property
  have sourceChart : NormalTube.IsNormalChart (inSpace surface) normal source.chart dom := ⟨sourceParam, sphere, hyp.unit⟩
  have targetChart : NormalTube.IsNormalChart (inSpace surface) normal target.chart dom' := ⟨targetParam, sphere, hyp.unit⟩
  obtain ⟨coord, coordReg, atBase, germ⟩ := RoundAreaTransport.chartTransition sourceChart sourceMem targetChart targetMem
    (ht.1.trans hs.1.symm)
  have rankComp : Function.Injective (fderiv ℝ (source.chart ∘ coord) target.base) :=
    (germ.fderiv_eq (𝕜 := ℝ)).symm ▸ ht.derivative_injective
  rw [fderiv_comp target.base (atBase.symm ▸ hs.smoothAt.differentiableAt (by simp))
    (coordReg.differentiableAt (by simp))] at rankComp
  have coordInj : Function.Injective (fderiv ℝ coord target.base) :=
    fun _ _ eq => rankComp (congrArg (fderiv ℝ source.chart (coord target.base)) eq)
  let graph (pos : Vec (dim+6)) := normalPoint pos (normal pos) (height pos)
  have sourceReg : ContDiffAt ℝ 2 (graph ∘ source.chart) source.base := graph_reg (hs.smoothAt.of_le (by simp))
    ((hyp.unit.1 _ _ hs).of_le (by simp)) ((hs.1.symm ▸ heightReg).comp _ (hs.smoothAt.of_le (by simp)))
  have graphGerm : graph ∘ target.chart =ᶠ[𝓝 target.base] (graph ∘ source.chart) ∘ coord :=
    germ.mono fun _ eq => congrArg graph eq.symm
  let ray := normalDirection point (normal point) (height point)
  have eq := oriented_reparam (base := target.base) (chart := graph ∘ source.chart)
    (atBase.symm ▸ sourceReg) (coordReg.of_le (by simp)) (atBase.symm ▸ rank) coordInj ray
  rw [atBase] at eq
  unfold reading
  simp only [hs.1, ht.1]
  congr 1
  change oriented (graph ∘ target.chart) target.base
    (normalDirection (target.chart target.base) (normal (target.chart target.base)) (height (target.chart target.base))) =
    oriented (graph ∘ source.chart) source.base
    (normalDirection (source.chart source.base) (normal (source.chart source.base)) (height (source.chart source.base)))
  rw [ht.1, hs.1]
  exact (oriented_germ graphGerm ray).trans eq

private theorem oriented_neg {size amb : ℕ} (chart : Vec size → Vec amb) (base : Vec size) (ray : Vec amb) :
    oriented chart base (-ray) = -oriented chart base ray := by
  have coeff : tangentCoeffs chart base (-ray) = -tangentCoeffs chart base ray := by
    change (metric chart base)⁻¹ *ᵥ (fun col => ⟪first chart base col, -ray⟫_ℝ) = _
    simp only [inner_neg_right]
    change (metric chart base)⁻¹ *ᵥ (-(fun col => ⟪first chart base col,ray⟫_ℝ)) = _
    exact Matrix.mulVec_neg _ _
  have proj : tangentPart chart base (-ray) = -tangentPart chart base ray := by
    simp only [tangentPart, coeff, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  dsimp only [oriented]
  rw [proj, show -ray - -tangentPart chart base ray = -(ray - tangentPart chart base ray) by abel, norm_neg, smul_neg]
  simpa only [neg_one_smul, neg_one_mul] using mean_smul_normal chart base (-1) (‖ray - tangentPart chart base ray‖⁻¹ • (ray - tangentPart chart base ray))

private theorem oriented_motion {size amb : ℕ} (motion : Vec amb ≃ₗᵢ[ℝ] Vec amb) {chart : Vec size → Vec amb}
    {base : Vec size} (reg : ContDiffAt ℝ 2 chart base) (ray : Vec amb) :
    oriented (motion ∘ chart) base (motion ray) = oriented chart base ray := by
  let linear := motion.toLinearIsometry.toContinuousLinearMap
  have firstEq (idx : Fin size) : first (motion ∘ chart) base idx = motion (first chart base idx) :=
    PatchJets.first_linear linear (reg.differentiableAt (by decide)) idx
  have secondEq (row col : Fin size) : second (motion ∘ chart) base row col = motion (second chart base row col) := by
    have near := (reg.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)).eventually (by simp)
    have germ : (fun x => first (motion ∘ chart) x col) =ᶠ[𝓝 base] linear ∘ (fun x => first chart x col) :=
      near.mono fun _ hx => PatchJets.first_linear linear hx.differentiableAt_one col
    exact (PatchJets.first_congr germ row).trans (PatchJets.first_linear linear (NormalTube.differentiableAt_first reg col) row)
  have metricEq : metric (motion ∘ chart) base = metric chart base := by
    ext row col; simp only [metric, firstEq, motion.inner_map_map]
  have coeff : tangentCoeffs (motion ∘ chart) base (motion ray) = tangentCoeffs chart base ray := by
    simp only [tangentCoeffs, metricEq, firstEq, motion.inner_map_map]
  have proj : tangentPart (motion ∘ chart) base (motion ray) = motion (tangentPart chart base ray) := by
    simp only [tangentPart, coeff, firstEq, map_sum, map_smul]
  let perp := ray - tangentPart chart base ray
  let unit := ‖perp‖⁻¹ • perp
  have form : secondForm (motion ∘ chart) base (motion unit) = secondForm chart base unit := by
    ext row col; simp only [secondForm, secondEq, motion.inner_map_map]
  dsimp only [oriented]
  rw [proj, ← map_sub, motion.norm_map, ← map_smul]
  change ((metric (motion ∘ chart) base)⁻¹ * secondForm (motion ∘ chart) base (motion unit)).trace = _
  rw [metricEq, form]
  rfl

theorem reading_motion (motion : Vec (dim+6) ≃ₗᵢ[ℝ] Vec (dim+6)) {sign : ℝ} (character : sign = 1 ∨ sign = -1)
    {patch : Patch (dim+4) (dim+6)} (here : patch.At (inSpace surface) point)
    (hyp : SignedHypersurface dim surface normal) (heightReg : ContDiffAt ℝ 2 height point)
    (normalSign : ∀ x ∈ inSpace surface, normal (motion x) = sign • motion (normal x))
    (heightSign : ∀ x ∈ inSpace surface, height (motion x) = sign * height x)
    (forceSign : ∀ x, force (motion x) = sign * force x) (clock : ℝ) :
    reading (RoundIsometricPatchTrace.transported motion patch) normal force clock height = sign * reading patch normal force clock height := by
  let graph (pos : Vec (dim+6)) := normalPoint pos (normal pos) (height pos)
  let ray (pos : Vec (dim+6)) := normalDirection pos (normal pos) (height pos)
  have graphEq (pos) (mem : pos ∈ inSpace surface) : graph (motion pos) = motion (graph pos) := by
    simp only [graph, normalPoint, heightSign _ mem, normalSign _ mem, map_add, map_smul]
    rcases character with rfl | rfl <;> simp
  have rayEq (pos) (mem : pos ∈ inSpace surface) : ray (motion pos) = sign • motion (ray pos) := by
    simp only [ray, normalDirection, heightSign _ mem, normalSign _ mem, map_add, map_smul]
    rcases character with rfl | rfl <;> simp
  have graphReg : ContDiffAt ℝ 2 (graph ∘ patch.chart) patch.base := graph_reg (here.smoothAt.of_le (by simp))
    ((hyp.unit.1 _ _ here).of_le (by simp)) ((here.1.symm ▸ heightReg).comp _ (here.smoothAt.of_le (by simp)))
  have germ : graph ∘ motion ∘ patch.chart =ᶠ[𝓝 patch.base] motion ∘ (graph ∘ patch.chart) :=
    here.locally_mem.mono fun _ hx => graphEq _ hx
  let src := patch.chart patch.base
  change oriented (graph ∘ motion ∘ patch.chart) patch.base (ray (motion src)) - (1-clock) * force (graph (motion src)) =
    sign * (oriented (graph ∘ patch.chart) patch.base (ray src) - (1-clock) * force (graph src))
  rw [oriented_germ germ, rayEq src here.locally_mem.self_of_nhds, graphEq src here.locally_mem.self_of_nhds, forceSign]
  rcases character with rfl | rfl
  · simp only [one_smul, one_mul, oriented_motion motion graphReg]
  · simp only [neg_one_smul, neg_one_mul, oriented_neg, oriented_motion motion graphReg]; ring

end Cartan.SignedGraphReadingTransport

import Cartan.Lib.PhysicalBochnerSurfaceTrace
import Cartan.Lib.PhysicalDistanceMassForms

noncomputable section

open Set InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace Cartan.PhysicalBochnerPrincipalData

open EuclidVar.Analysis.GeometricMeasure.Submanifold PhysicalBochnerTubeDifferential PhysicalBochnerSurfaceTrace
open PhysicalDistanceMassForms PhysicalChordGauge PhysicalDistanceBochnerForms

def HasSpectrum (dim : ℕ) (center : PhysicalCenter) (distance : Vec (dim + 6) → ℝ) (base : Vec (dim + 6)) : Prop :=
  ∃ (frame : Fin (dim + 4) → Vec (dim + 6)) (curv : Fin (dim + 4) → ℝ), Orthonormal ℝ frame ∧
    (∀ slot, frame slot ∈ tangentSpaceT (centerSet dim center) base) ∧
    (∀ slot, fderiv ℝ (gradient distance) base (frame slot) = -curv slot • frame slot) ∧
    fiberPotential curv ≤ (if dim = 4 then 4393 else 1346) ∧ |fiberTrace curv| ≤ traceCap dim

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {distance : Vec (dim + 6) → ℝ}

theorem transport (coord : TubeCoordinate dim center normal distance) (motion : Vec (dim + 6) →ₗᵢ[ℝ] Vec (dim + 6))
    (preserves : MapsTo motion (centerSet dim center) (centerSet dim center)) {sign : ℝ} (unit : sign = 1 ∨ sign = -1)
    (law : ∀ point ∈ centerSet dim center, normal (motion point) = sign • motion (normal point))
    {point : Vec (dim + 6)} (spec : HasSpectrum dim center distance point) :
    HasSpectrum dim center distance (motion point) := by
  obtain ⟨frame, curv, orth, tangent, rates, potential, trace⟩ := spec
  let deriv := (gradient_regular coord.1).differentiable (by decide)
  have germ : EqOn (gradient distance ∘ motion) (fun arg => sign • motion (gradient distance arg)) (centerSet dim center) := by
    intro arg member
    change gradient distance (motion arg) = sign • motion (gradient distance arg)
    rw [(center_read coord (preserves member)).2, (center_read coord member).2, law _ member]
  have mapped : Orthonormal ℝ (motion ∘ frame) := orthonormal_iff_ite.mpr fun first last =>
    (motion.inner_map_map ..).trans (orthonormal_iff_ite.mp orth first last)
  refine ⟨motion ∘ frame, fun slot => sign * curv slot, mapped, fun slot =>
    SlabGaugeTangentGeometry.map_tangent_le motion preserves ⟨_, tangent slot, rfl⟩, ?_, ?_, ?_⟩
  · intro slot
    have entry := tangent_derivatives_agree ((deriv _).hasFDerivAt.comp point motion.toContinuousLinearMap.hasFDerivAt)
      ((motion.toContinuousLinearMap.hasFDerivAt.comp point (deriv point).hasFDerivAt).const_smul sign) germ (tangent slot)
    change fderiv ℝ (gradient distance) (motion point) (motion (frame slot)) =
      sign • motion (fderiv ℝ (gradient distance) point (frame slot)) at entry
    rw [rates, map_smul, smul_smul, mul_neg] at entry
    exact entry
  · rcases unit with rfl | rfl <;> simpa [fiberPotential] using potential
  · rcases unit with rfl | rfl <;> simpa [fiberTrace] using trace

theorem closed_spectrum (row : dim = 4 ∨ dim = 6) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (coord : TubeCoordinate dim center normal distance) :
    IsClosed {base : centerSet dim center | HasSpectrum dim center distance base.val} := by
  classical
  let Surface := ↥(centerSet dim center)
  let Frames := Fin (dim + 4) → Metric.sphere (0 : Vec (dim + 6)) 1
  let Pairs := Surface × Frames
  let base : Pairs → Vec (dim + 6) := fun pair => pair.1.val
  let vec (slot : Fin (dim + 4)) : Pairs → Vec (dim + 6) := fun pair => (pair.2 slot).val
  let rate (slot : Fin (dim + 4)) (pair : Pairs) := fderiv ℝ (gradient distance) (base pair) (vec slot pair)
  let curv (slot : Fin (dim + 4)) (pair : Pairs) := -⟪vec slot pair, rate slot pair⟫_ℝ
  have baseCont : Continuous base := continuous_subtype_val.comp continuous_fst
  have vecCont (slot) : Continuous (vec slot) := continuous_subtype_val.comp ((continuous_apply slot).comp continuous_snd)
  have rateCont (slot) : Continuous (rate slot) :=
    (((gradient_regular coord.1).continuous_fderiv (by decide)).comp baseCont).clm_apply (vecCont slot)
  have curvCont (slot) : Continuous (curv slot) := ((vecCont slot).inner (rateCont slot)).neg
  have projCont : Continuous fun pair : Pairs => tangentProjectionT (centerSet dim center) (base pair) :=
    (continuousOn_iff_continuous_domRestrict.mp ((tangent_basics.2 _ _ _ _ (center_charts row tube)).2)).comp continuous_fst
  let good : Set Pairs := {pair | (∀ first last, ⟪vec first pair, vec last pair⟫_ℝ = if first = last then 1 else 0) ∧
    (∀ slot, tangentProjectionT (centerSet dim center) (base pair) (vec slot pair) = vec slot pair) ∧
    (∀ slot, rate slot pair = -curv slot pair • vec slot pair) ∧
    ((dim + 4 : ℕ) : ℝ) + (∑ slot, curv slot pair ^ 2) ≤ (if dim = 4 then 4393 else 1346) ∧
    |∑ slot, curv slot pair| ≤ traceCap dim}
  have closedAll {indices : Type} {pred : indices → Pairs → Prop} (closed : ∀ idx, IsClosed {pair | pred idx pair}) :
      IsClosed {pair | ∀ idx, pred idx pair} := by simpa only [ofPred_forall] using isClosed_iInter closed
  have closed : IsClosed good := by
    exact (closedAll fun first => closedAll fun last =>
      isClosed_eq ((vecCont first).inner (vecCont last)) continuous_const).inter <|
      (closedAll fun slot => isClosed_eq (projCont.clm_apply (vecCont slot)) (vecCont slot)).inter <|
      (closedAll fun slot => isClosed_eq (rateCont slot) ((curvCont slot).neg.smul (vecCont slot))).inter <|
      (isClosed_le (continuous_const.add (continuous_finsetSum _ fun slot _ => (curvCont slot).pow 2)) continuous_const).inter
      (isClosed_le (continuous_finsetSum _ fun slot _ => curvCont slot).abs continuous_const)
  have image : Prod.fst '' good = {base : Surface | HasSpectrum dim center distance base.val} := by
    ext point
    constructor
    · rintro ⟨⟨foot, dirs⟩, data, rfl⟩
      obtain ⟨orth, proj, eigen, pot, trace⟩ := data
      exact ⟨fun slot => (dirs slot).val, fun slot => curv slot (foot, dirs), orthonormal_iff_ite.mpr orth,
        fun slot => (tangentSpaceT _ _).starProjection_eq_self_iff.mp (proj slot), eigen, pot, trace⟩
    · rintro ⟨frame, values, orth, tan, eigen, pot, trace⟩
      let dirs : Frames := fun slot => ⟨frame slot, mem_sphere_zero_iff_norm.mpr (orth.1 slot)⟩
      have eqn (slot) : curv slot (point, dirs) = values slot := by
        change -⟪frame slot, fderiv ℝ (gradient distance) point.val (frame slot)⟫_ℝ = _
        rw [eigen, real_inner_smul_right, real_inner_self_eq_norm_sq, orth.1]; ring
      refine ⟨(point, dirs), ⟨orthonormal_iff_ite.mp orth, fun slot =>
        (tangentSpaceT _ _).starProjection_eq_self_iff.mpr (tan slot), ?_, ?_, ?_⟩, rfl⟩
      · intro slot; rw [eqn]; exact eigen slot
      · simpa only [eqn, fiberPotential] using pot
      · simpa only [eqn, fiberTrace] using trace
  rw [← image]
  exact isClosedMap_fst_of_compactSpace good closed

end Cartan.PhysicalBochnerPrincipalData

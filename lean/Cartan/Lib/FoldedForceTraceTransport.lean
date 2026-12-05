import Cartan.Lib.FoldedForceRayAlgebra

noncomputable section

namespace Cartan.FoldedForceTraceTransport

open FoldedForceRayAlgebra FoldedMeridianCofactor
open scoped InnerProductSpace

def area (jet : Jet) := areaNormal jet.point (jet.tangent 0) (jet.tangent 1)

structure Gauge (raw phys : Jet) (scale length : ℝ) where
  drift : Fin 2 → ℝ
  hess : Fin 2 → Fin 2 → ℝ
  pointEq : raw.point = axialStretch scale (length • phys.point)
  tangentEq : ∀ idx, raw.tangent idx = axialStretch scale (length • phys.tangent idx + drift idx • phys.point)
  secondEq : ∀ idx jdx, raw.second idx jdx = axialStretch scale (length • phys.second idx jdx +
    drift idx • phys.tangent jdx + drift jdx • phys.tangent idx + hess idx jdx • phys.point)

def factor (scale length radius : ℝ) := length^3 * scale * radius⁻¹

def adjEntry (phys : Jet) (idx jdx : Fin 2) := (-1 : ℝ)^(idx.val + jdx.val) *
  ⟪phys.tangent (other idx),phys.tangent (other jdx)⟫_ℝ

def traceNumerator (phys : Jet) := ∑ idx : Fin 2, ∑ jdx : Fin 2,
  adjEntry phys idx jdx * ⟪area phys, phys.second idx jdx⟫_ℝ

theorem normal_transform {raw phys : Jet} {scale length : ℝ} (gauge : Gauge raw phys scale length)
    (hs : 0 < scale) (radius : ℝ) : blade raw radius = factor scale length radius • axialStretch scale⁻¹ (area phys) := by
  simp only [blade, scaled, gauge.pointEq, gauge.tangentEq, divisor, Fin.isValue, one_ne_zero, ↓reduceIte,
    blade_transform _ _ _ _ _ hs, factor, area]

theorem coefficient_transform {raw phys : Jet} {scale length radius : ℝ} (gauge : Gauge raw phys scale length)
    (hr : 0 < radius) (unit : ⟪phys.point,phys.point⟫_ℝ = 1) (perps : ∀ idx, ⟪phys.point,phys.tangent idx⟫_ℝ = 0)
    (idx jdx : Fin 2) : coefficient raw (scale^2) radius idx jdx / divisor radius idx / divisor radius jdx =
    (scale^2 * length^4 / radius^2) * adjEntry phys idx jdx := by
  simp only [coefficient, scaled, gauge.pointEq, gauge.tangentEq, wedgePair_transform, unit, perps, zero_mul,
    sub_zero, one_mul, adjEntry]
  fin_cases idx <;> fin_cases jdx <;> norm_num [divisor, other] <;> field_simp [hr.ne'] <;> try ring
  exact Or.inl trivial

theorem pairing_transform {raw phys : Jet} {scale length : ℝ} (gauge : Gauge raw phys scale length)
    (hs : 0 < scale) (radius : ℝ) (idx jdx : Fin 2) :
    ⟪blade raw radius, raw.second idx jdx⟫_ℝ = factor scale length radius * length * ⟪area phys,phys.second idx jdx⟫_ℝ := by
  have perp := area_perps phys.point (phys.tangent 0) (phys.tangent 1)
  have pt : ⟪area phys,phys.point⟫_ℝ = 0 := perp.1
  have pv (axis : Fin 2) : ⟪area phys,phys.tangent axis⟫_ℝ = 0 := by fin_cases axis; exact perp.2.1; exact perp.2.2
  rw [normal_transform gauge hs, gauge.secondEq]
  simp [real_inner_smul_left, stretch_inner hs, inner_add_right, real_inner_smul_right, pv, pt, mul_assoc]

theorem contraction_transform {raw phys : Jet} {scale length radius : ℝ} (gauge : Gauge raw phys scale length)
    (hs : 0 < scale) (hr : 0 < radius) (unit : ⟪phys.point,phys.point⟫_ℝ = 1)
    (perps : ∀ idx, ⟪phys.point,phys.tangent idx⟫_ℝ = 0) :
    contraction raw (scale^2) radius =
    (scale^2 * length^4 / radius^2 * factor scale length radius * length) * traceNumerator phys := by
  unfold contraction traceNumerator
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro idx _
  apply Finset.sum_congr rfl
  intro jdx _
  rw [pairing_transform gauge hs]
  linear_combination (factor scale length radius * length * ⟪area phys, phys.second idx jdx⟫_ℝ) *
    coefficient_transform gauge hr unit perps idx jdx

theorem meridian_trace {points : Field (Vec 4)} {beta label : ℝ} (dim : ℕ) :
    let jet := jetAt points beta label
    ⟪jet.point,jet.point⟫_ℝ = 1 → (∀ idx, ⟪jet.point,jet.tangent idx⟫_ℝ = 0) →
    (((physicalGeometry dim points beta label).metric)⁻¹ * (physicalGeometry dim points beta label).secondForm).trace =
    traceNumerator jet / ‖area jet‖^3 := by
  intro jet unit perps
  let metric : SqMat 2 := Matrix.gram ℝ ![jet.tangent 0,jet.tangent 1]
  have det : metric.det = ‖area jet‖^2 := (sphere_gram _ _ _ unit (perps 0) (perps 1)).symm
  have hm : (physicalGeometry dim points beta label).metric = metric := by
    ext idx jdx; fin_cases idx <;> fin_cases jdx <;> rfl
  have hf (idx jdx : Fin 2) : (physicalGeometry dim points beta label).secondForm idx jdx =
      ‖area jet‖⁻¹ * ⟪area jet,jet.second idx jdx⟫_ℝ := by
    change ⟪jet.second idx jdx, ‖area jet‖⁻¹ • area jet⟫_ℝ = _
    rw [real_inner_smul_right,real_inner_comm]
  rw [hm, Matrix.inv_def, det, Ring.inverse_eq_inv]
  simp [Matrix.adjugate_fin_two, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.smul_apply, Fin.sum_univ_two, hf,
    traceNumerator, adjEntry, other, metric, Matrix.gram_apply, div_eq_mul_inv, real_inner_comm (jet.tangent 1) (jet.tangent 0)]
  ring

theorem trace_decomp (dim : ℕ) (points : Field (Vec 4)) (beta label : ℝ) :
    let jet := jetAt points beta label
    ⟪jet.point,jet.point⟫_ℝ = 1 → (∀ idx, ⟪jet.point,jet.tangent idx⟫_ℝ = 0) →
    (physicalGeometry dim points beta label).trace =
    (traceNumerator jet / ‖area jet‖^2 - (∑ idx : Fin 3, gap (area jet).ofLp idx / gap jet.point.ofLp idx) -
      (dim - 1 : ℕ) * (area jet 2 / jet.point 2)) / ‖area jet‖ := by
  intro jet unit perps
  have gapDir (idx : Fin 3) : gap (direction (area jet)).ofLp idx = ‖area jet‖⁻¹ * gap (area jet).ofLp idx := by
    fin_cases idx <;> simp [gap, direction, PiLp.smul_apply] <;> ring
  change (((physicalGeometry dim points beta label).metric)⁻¹ * (physicalGeometry dim points beta label).secondForm).trace +
    (∑ idx : Fin 3, -(gap (direction (area jet)).ofLp idx / gap jet.point.ofLp idx)) +
    (dim - 1 : ℕ) * (-(‖area jet‖⁻¹ * area jet 2) / jet.point 2) = _
  rw [meridian_trace (points := points) dim unit perps]
  simp only [gapDir, Fin.sum_univ_three, div_eq_mul_inv, inv_pow]; ring

theorem trace_transport (dim : ℕ) (points : Field (Vec 4)) (beta label : ℝ) {raw : Jet} {scale length radius : ℝ}
    (gauge : Gauge raw (jetAt points beta label) scale length) (hs : 0 < scale) (hl : 0 < length) (hr : 0 < radius)
    (dimEq : (dim - 1 : ℕ) * scale^2 = 3) : let phys := jetAt points beta label
    ⟪phys.point,phys.point⟫_ℝ = 1 → (∀ idx, ⟪phys.point,phys.tangent idx⟫_ℝ = 0) → area phys ≠ 0 →
    rayTrace raw (scale^2) radius = factor scale length radius * ‖area phys‖ / (length * ‖blade raw radius‖) *
      (physicalGeometry dim points beta label).trace := by
  intro phys unit perps hn
  have hnorm := normal_transform gauge hs radius
  have hmass : mass (scale^2) (blade raw radius) = (factor scale length radius)^2 * ‖area phys‖^2 := by
    rw [hnorm, mass_stretch scale _ hs]
  have gp (idx : Fin 3) : gap raw.point.ofLp idx = length * gap phys.point.ofLp idx := by
    rw [gauge.pointEq, show axialStretch scale (length • phys.point) = length • axialStretch scale phys.point from FoldedMeridianUndilation.stretch_smul .., gap_scale]
  have gn (idx : Fin 3) : gap (blade raw radius).ofLp idx = factor scale length radius * gap (area phys).ofLp idx := by
    rw [hnorm, gap_scale]
  have gapEq : (∑ idx : Fin 3, gap (blade raw radius).ofLp idx / gap raw.point.ofLp idx) =
      (factor scale length radius / length) * ∑ idx : Fin 3, gap (area phys).ofLp idx / gap phys.point.ofLp idx := by
    simp only [gp, gn, Finset.mul_sum]; apply Finset.sum_congr rfl; intro idx _; ring
  have axEq : 3 * blade raw radius 2 / raw.point 2 = (factor scale length radius / length) *
      (dim - 1 : ℕ) * (area phys 2 / phys.point 2) := by
    rw [hnorm, gauge.pointEq, ← dimEq]
    change _ * (_ * (scale⁻¹ * area phys 2)) / (scale * (length * phys.point 2)) = _
    simp only [div_eq_mul_inv, mul_inv_rev]; field_simp [hs.ne'] <;> ring
  have hm : ‖area phys‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  change (contraction raw (scale^2) radius / mass (scale^2) (blade raw radius) - _ - _) / _ = _
  rw [contraction_transform gauge hs hr unit perps, hmass, gapEq, axEq, trace_decomp dim points beta label unit perps]
  change _ = _ * ((traceNumerator phys / ‖area phys‖^2 - _ - _) / ‖area phys‖)
  simp only [factor, div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv]
  field_simp [hs.ne',hr.ne',hl.ne',hm] <;> ring

end Cartan.FoldedForceTraceTransport

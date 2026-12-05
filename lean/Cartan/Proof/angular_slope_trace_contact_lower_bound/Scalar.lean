import Mathlib

namespace Cartan.Proof.AngularTraceContact

private theorem product_bound {left right leftBound rightBound : ℝ}
    (hl : |left| ≤ leftBound) (hr : |right| ≤ rightBound) : |left * right| ≤ leftBound * rightBound := by
  rw [abs_mul]; exact mul_le_mul hl hr (abs_nonneg _) ((abs_nonneg _).trans hl)

theorem combine {slope value speed curvature thirdSize traceSize traceGrad force forceGrad scale : ℝ}
    {center quotient prescribed weight rate trace delta : ℝ}
    {dCenter dQuotient dPrescribed dWeight dTrace dDelta : ℝ}
    (hs : 0 ≤ slope) (hr : 0 ≤ rate) (hrate : rate ≤ 3 * curvature * slope) (hf1 : force ≤ 1)
    (hc : |center| ≤ force) (hq : |quotient| ≤ traceSize) (hp : |prescribed| ≤ force)
    (hw : |weight| ≤ speed) (hdc : |dCenter| ≤ forceGrad * slope)
    (hdq : |dQuotient| ≤ traceGrad * slope) (hdp : |dPrescribed| ≤ forceGrad * slope)
    (hdw : |dWeight| ≤ 3 * curvature * slope) (hdelta : |delta| ≤ 4 * curvature * slope)
    (hddelta : |dDelta| ≤ (4 * thirdSize + 8 * curvature ^ 2) * slope ^ 2 +
      4 * curvature * scale ^ 2 * |value| * slope)
    (htrace : trace = -(center + value * quotient) + weight * prescribed + delta)
    (hdtrace : dTrace = -(dCenter + (value * dQuotient + quotient * slope ^ 2)) +
      (weight * dPrescribed + prescribed * dWeight) + dDelta) :
    (scale ^ 2 - (traceSize + 4 * thirdSize + 17 * curvature ^ 2 + 3 * curvature)) * slope ^ 2 -
      ((traceGrad + 8 * curvature * scale ^ 2) * |value| + ((1 + speed) * forceGrad + 3 * curvature * force)) * slope -
      scale ^ 2 * (traceSize * value ^ 2 + (1 + speed) * force * |value|) ≤
      dTrace - |prescribed| * rate * slope - rate ^ 2 + scale ^ 2 * (value * trace + slope ^ 2) := by
  have hbase := (abs_add_le center (value * quotient)).trans
    (add_le_add hc (product_bound (le_refl |value|) hq))
  have hnbase : |-(center + value * quotient)| ≤ force + |value| * traceSize := by rwa [abs_neg]
  have hrem : |trace| ≤ (1 + speed) * force + |value| * traceSize + 4 * curvature * slope := by
    rw [htrace]
    calc
      _ ≤ _ := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
        (add_le_add hnbase (product_bound hw hp))) hdelta)
      _ = _ := by ring
  have hlow : -(traceSize + 4 * thirdSize + 8 * curvature ^ 2) * slope ^ 2 -
      (traceGrad + 4 * curvature * scale ^ 2) * |value| * slope -
      ((1 + speed) * forceGrad + 3 * curvature * force) * slope ≤ dTrace := by
    rw [hdtrace]
    linarith only [(abs_le.mp hdc).2,
      (abs_le.mp (product_bound (le_refl |value|) hdq)).2,
      (abs_le.mp (product_bound hq (abs_of_nonneg (sq_nonneg slope)).le)).2,
      (abs_le.mp (product_bound hw hdp)).1, (abs_le.mp (product_bound hp hdw)).1,
      (abs_le.mp hddelta).1]
  have hheight : -(scale ^ 2 * ((1 + speed) * force * |value| + traceSize * value ^ 2 +
      4 * curvature * |value| * slope)) ≤ scale ^ 2 * (value * trace) := calc
    _ = scale ^ 2 * (-(|value| * ((1 + speed) * force + |value| * traceSize + 4 * curvature * slope))) := by
      rw [← sq_abs value]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le.mp (product_bound (le_refl |value|) hrem)).1 (sq_nonneg _)
  have hpenalty : |prescribed| * rate * slope ≤ 3 * curvature * slope ^ 2 := calc
    _ ≤ (1 * (3 * curvature * slope)) * slope :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hp.trans hf1) hrate hr zero_le_one) hs
    _ = _ := by ring
  linarith only [hlow, hheight, hpenalty, pow_le_pow_left₀ hr hrate 2]

end Cartan.Proof.AngularTraceContact

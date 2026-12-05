import Cartan.Lib.MovingAngularTubeJets

noncomputable section

open scoped Topology
open Filter

namespace Cartan.AngularCylinder

theorem traceCoefficient_punctured_limit {dim : ℕ} (tube : AngularTube dim) (base : Point dim)
    (curvatures : Fin dim → ℝ) : Tendsto (tube.traceCoefficient base curvatures) (𝓝[≠] 0)
      (𝓝 (tube.traceCoefficient base curvatures 0)) := by
  have ht : HasDerivAt Real.tan 1 0 := by simpa using Real.hasDerivAt_tan (x := 0) (by simp)
  have hquot : Tendsto (fun height : ℝ => Real.tan height / height) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp ht
  have hratio : Tendsto tanRatio (𝓝[≠] 0) (𝓝 (tanRatio 0)) := by
    rw [show tanRatio 0 = 1 by simp [tanRatio]]
    apply hquot.congr'
    filter_upwards [self_mem_nhdsWithin] with height hh
    simp [tanRatio, show height ≠ 0 from hh]
  apply hratio.mul
  apply tendsto_finsetSum _
  intro i _
  exact tendsto_const_nhds.div ((tendsto_const_nhds.sub (tendsto_const_nhds.mul
    (ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)))) (by simp)

theorem traceDifference_limit_of_identity {dim : ℕ} (tube : AngularTube dim) (base : Point dim)
    (curvatures : Fin dim → ℝ) (drift : ℝ → ℝ)
    (h : ∀ height : ℝ, |height| < tube.radius → tube.traceAt drift base height =
      tube.traceAt drift base 0 + height * tube.traceCoefficient base curvatures height) :
    Tendsto (fun height : ℝ => (tube.traceAt drift base height - tube.traceAt drift base 0) / height)
      (𝓝[≠] 0) (𝓝 (tube.traceCoefficient base curvatures 0)) := by
  apply (traceCoefficient_punctured_limit tube base curvatures).congr'
  have hnear : ∀ᶠ height : ℝ in 𝓝 0, |height| < tube.radius :=
    (continuous_abs.tendsto 0).eventually_lt tendsto_const_nhds (by simpa using tube.radius_pos)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with height hh hne
  rw [h height hh]
  field_simp [show height ≠ 0 from hne] <;> ring

end Cartan.AngularCylinder

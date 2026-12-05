import Cartan.Lib.MeridianResidualTwoJet

noncomputable section

open Function Filter Topology

namespace Cartan.FoldedMeridianTraceJetLimits

open MeridianResidualTwoJet FoldedMeridianCofactor

def fieldJet (field : Field (Vec 4)) (site : ℝ × ℝ) : SpatialJet 2 4 :=
  (field site.1 site.2, fun index => derivAxis index field site.1 site.2,
    fun row col => derivAxis row (derivAxis col field) site.1 site.2)

private theorem trace_fieldJet (dim : ℕ) (field : Field (Vec 4)) (site : ℝ × ℝ) :
    (physicalGeometry dim field site.1 site.2).trace = traceOnJet dim (fieldJet field site) := rfl

set_option maxHeartbeats 900000 in
theorem trace_limit {Index : Type*} {along : Filter Index} (dim : ℕ) {site : ℝ × ℝ}
    {fields : Index → Field (Vec 4)} {field : Field (Vec 4)}
    (values : Tendsto (fun sample => uncurry (fields sample) site) along (𝓝 (uncurry field site)))
    (first : ∀ index, Tendsto (fun sample => derivAxis index (fields sample) site.1 site.2) along
      (𝓝 (derivAxis index field site.1 site.2)))
    (second : ∀ row col, Tendsto (fun sample => derivAxis row (derivAxis col (fields sample)) site.1 site.2)
      along (𝓝 (derivAxis row (derivAxis col field) site.1 site.2)))
    (normalUnit : ‖compactNormal field site.1 site.2‖ = 1)
    (indep : LinearIndependent ℝ (fun index => derivAxis index field site.1 site.2))
    (axial : 0 < field site.1 site.2 2) (gaps : ∀ index, 0 < gap (field site.1 site.2).ofLp index) :
    Tendsto (fun sample => (physicalGeometry dim (fields sample) site.1 site.2).trace) along
      (𝓝 (physicalGeometry dim field site.1 site.2).trace) := by
  have jets : Tendsto (fun sample => fieldJet (fields sample) site) along (𝓝 (fieldJet field site)) := by
    apply values.prodMk_nhds
    apply Filter.Tendsto.prodMk_nhds
    · exact tendsto_pi_nhds.mpr first
    · exact tendsto_pi_nhds.mpr fun row => tendsto_pi_nhds.mpr (second row)
  let data := fieldJet field site
  have nonzero : areaNormal data.1 (data.2.1 0) (data.2.1 1) ≠ 0 := by
    intro vanish
    change ‖direction (areaNormal data.1 (data.2.1 0) (data.2.1 1))‖ = 1 at normalUnit
    simp [vanish, direction] at normalUnit
  simp only [trace_fieldJet]
  exact (traceOnJet_smooth dim (data := data) nonzero (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr indep)
    (fun index => (gaps index).ne') axial.ne').continuousAt.tendsto.comp jets

end Cartan.FoldedMeridianTraceJetLimits

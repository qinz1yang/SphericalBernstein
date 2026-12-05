import Cartan.Lib.FoldedGateSheetLimits

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedGateHeightLimits

open Folded SharpContinuation FoldedGateSheetLimits

structure SignedContinuous (height : Field ℝ) : Prop where
  continuousHeight : ContinuousOn (Function.uncurry height) (univ ×ˢ labels)
  odd : ∀ logq label, label ∈ labels → height logq (-label) = -height logq label

def ExpStripControl (heights : ℕ → Field ℝ) : Prop :=
  ∀ upper : ℝ, 0 < upper → ∃ bound : ℝ, 0 ≤ bound ∧
    ∀ index first second left right, Real.exp first ≤ upper → Real.exp second ≤ upper →
      left ∈ labels → right ∈ labels →
      |heights index first left - heights index second right| ≤
        bound * (|Real.exp first - Real.exp second| + |left - right|)

def StripLimit (heights : ℕ → Field ℝ) (height : Field ℝ) : Prop :=
  ∀ upper : ℝ, TendstoUniformlyOn (fun index => Function.uncurry (heights index))
    (Function.uncurry height) atTop (Iic upper ×ˢ labels)

structure ChamberTwoJetLimit (heights : ℕ → Field ℝ) (height : Field ℝ) : Prop where
  first : ∀ logq label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) → ∀ axis : Fin 2,
    Tendsto (fun index => derivAxis axis (heights index) logq label) atTop
      (𝓝 (derivAxis axis height logq label))
  second : ∀ logq label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) → ∀ first second : Fin 2,
    Tendsto (fun index => derivAxis first (derivAxis second (heights index)) logq label) atTop
      (𝓝 (derivAxis first (derivAxis second height) logq label))

def PrescribedTrace (dim : ℕ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ)
    (time : ℝ) (height : Field ℝ) : Prop :=
  ∀ beta label, interior beta label → ∀ axis : Vec dim, ‖axis‖ = 1 →
    let graph := physicalAngularGraph (parameter dim) sectionMap height
    (physicalGeometry dim graph beta label).trace = (1 - time) * force (meridianPoint axis (graph beta label))

theorem closedJet_of_limits {param : ℝ} {sectionMap : Field (Vec 4)} {heights : ℕ → Field ℝ}
    {height : Field ℝ} (bounds : ∀ index, ClosedJet param sectionMap (heights index))
    (values : StripLimit heights height) (jets : ChamberTwoJetLimit heights height) :
    ClosedJet param sectionMap height := by
  constructor
  · intro logq label valid
    have converges : Tendsto (fun index => heights index logq label) atTop (𝓝 (height logq label)) :=
      (values logq).tendsto_at (x := (logq, label)) ⟨Set.mem_Iic.mpr (le_refl logq), valid⟩
    exact le_of_tendsto converges.abs (.of_forall fun index => (bounds index).1 logq label valid)
  · intro logq label inside
    let slice := measureSlice (sectionSlice sectionMap) param logq label
    let slope : ℝ × ℝ → ℝ := fun pair => Real.sqrt
      ((timeRate param logq * pair.1 - slice.drift * pair.2) ^ 2 / (1 + slice.speed ^ 2) +
        pair.2 ^ 2 / slice.length ^ 2)
    have continuousSlope : Continuous slope := by dsimp [slope]; fun_prop
    let pair (field : Field ℝ) := (derivAxis 0 field logq label, derivAxis 1 field logq label)
    have coordinates : Tendsto (fun index => pair (heights index)) atTop (𝓝 (pair height)) :=
      (jets.first logq label inside 0).prodMk_nhds (jets.first logq label inside 1)
    have converges : Tendsto (fun index => Real.sqrt (slopeSq param sectionMap (heights index) logq label))
        atTop (𝓝 (Real.sqrt (slopeSq param sectionMap height logq label))) := by
      change Tendsto (fun index => slope (pair (heights index))) atTop (𝓝 (slope (pair height)))
      exact (continuousSlope.tendsto (pair height)).comp coordinates
    exact le_of_tendsto converges (.of_forall fun index => (bounds index).2 logq label inside)

theorem sheets_subsequence {dim : ℕ} {surfaces : ℕ → FoldedGateImages.Surface dim}
    {limit : FoldedGateImages.Surface dim} {select : ℕ → ℕ}
    (sheets : SmoothSheetLimit surfaces limit) (increasing : StrictMono select) :
    SmoothSheetLimit (fun index => surfaces (select index)) limit := by
  have cofinal := increasing.tendsto_atTop
  refine ⟨sheets.1.comp cofinal, ?_⟩
  intro point member
  obtain ⟨window, charts, chart, center, presents, eventual, derivatives⟩ := sheets.2 point member
  refine ⟨window, fun index => charts (select index), chart, center, presents, cofinal.eventually eventual,
    fun order entourage member => cofinal.eventually (derivatives order entourage member)⟩

end Cartan.FoldedGateHeightLimits

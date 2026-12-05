import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.SheetJetConvergence

noncomputable section

open Function Filter Topology
open scoped ContDiff

namespace Cartan.PlanarFieldTwoJetLimits

open PhysicalChamberJets SheetJetConvergence

variable {Index Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  {along : Filter Index} {site : ℝ × ℝ}

private theorem linear_limit {maps : Index → (ℝ × ℝ →L[ℝ] Target)} {limit : ℝ × ℝ →L[ℝ] Target}
    (columns : ∀ index : Fin 2, Tendsto (fun sample => maps sample (axis index)) along
      (𝓝 (limit (axis index)))) : Tendsto maps along (𝓝 limit) := by
  let left := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) Target (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let right := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) Target (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have restore (linear : ℝ × ℝ →L[ℝ] Target) : left (linear (axis 0)) + right (linear (axis 1)) = linear := by
    apply ContinuousLinearMap.ext
    intro point
    change point.1 • linear (1, 0) + point.2 • linear (0, 1) = linear point
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have combined := (left.continuous.continuousAt.tendsto.comp (columns 0)).add
    (right.continuous.continuousAt.tendsto.comp (columns 1))
  simpa only [comp_apply, restore] using combined

variable {fields : Index → Field Target} {field : Field Target}

theorem of_partials (smooth : ∀ sample, ContDiffAt ℝ ∞ (uncurry (fields sample)) site)
    (regular : ContDiffAt ℝ ∞ (uncurry field) site)
    (values : Tendsto (fun sample => uncurry (fields sample) site) along (𝓝 (uncurry field site)))
    (first : ∀ index, Tendsto (fun sample => derivAxis index (fields sample) site.1 site.2) along
      (𝓝 (derivAxis index field site.1 site.2)))
    (second : ∀ row col, Tendsto (fun sample => derivAxis row (derivAxis col (fields sample)) site.1 site.2)
      along (𝓝 (derivAxis row (derivAxis col field) site.1 site.2))) :
    JetsThrough along 2 (fun sample => uncurry (fields sample)) (fun _ => site) (uncurry field) site := by
  apply JetsThrough.of_fderiv values
  apply JetsThrough.of_fderiv
  · apply linear_limit
    intro index
    have alongAxis sample := axis_eq_fderiv (pair := site) ((smooth sample).differentiableAt (by simp)) index
    simpa only [alongAxis, axis_eq_fderiv (pair := site) (regular.differentiableAt (by simp))] using first index
  · apply jetsThrough_zero
    apply linear_limit
    intro row
    apply linear_limit
    intro col
    have alongAxes sample := second_axis_eq (pair := site) ((smooth sample).of_le (by simp)) row col
    simpa only [alongAxes, second_axis_eq (pair := site) (regular.of_le (by simp))] using second row col

theorem partials_of_jets (smooth : ∀ sample, ContDiffAt ℝ ∞ (uncurry (fields sample)) site)
    (regular : ContDiffAt ℝ ∞ (uncurry field) site)
    (jets : JetsThrough along 2 (fun sample => uncurry (fields sample)) (fun _ => site) (uncurry field) site) :
    (∀ index, Tendsto (fun sample => derivAxis index (fields sample) site.1 site.2) along
      (𝓝 (derivAxis index field site.1 site.2))) ∧
    ∀ row col, Tendsto (fun sample => derivAxis row (derivAxis col (fields sample)) site.1 site.2) along
      (𝓝 (derivAxis row (derivAxis col field) site.1 site.2)) := by
  constructor
  · intro index
    have alongAxis sample := axis_eq_fderiv (pair := site) ((smooth sample).differentiableAt (by simp)) index
    simp only [alongAxis, axis_eq_fderiv (pair := site) (regular.differentiableAt (by simp))]
    exact (ContinuousLinearMap.apply ℝ Target (axis index)).continuous.continuousAt.tendsto.comp jets.fderiv.values
  · intro row col
    have alongAxes sample := second_axis_eq (pair := site) ((smooth sample).of_le (by simp)) row col
    simp only [alongAxes, second_axis_eq (pair := site) (regular.of_le (by simp))]
    exact (ContinuousLinearMap.apply ℝ Target (axis col)).continuous.continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] Target) (axis row)).continuous.continuousAt.tendsto.comp
        jets.fderiv.fderiv.values)

theorem with_base {maps : Index → (ℝ × ℝ) → Target} {limit : (ℝ × ℝ) → Target} {order : ℕ}
    (smooth : ∀ sample, ContDiffAt ℝ ∞ (maps sample) site) (regular : ContDiffAt ℝ ∞ limit site)
    (jets : JetsThrough along order maps (fun _ => site) limit site) :
    JetsThrough along order (fun sample point => (point, maps sample point)) (fun _ => site)
      (fun point => (point, limit point)) site := by
  intro degree bound
  have smoothId : ContDiffAt ℝ ∞ (fun point : ℝ × ℝ => point) site := contDiffAt_id
  rw [iteratedFDeriv_prodMk smoothId regular (by simp)]
  let product := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin degree => ℝ × ℝ) (ℝ × ℝ) Target
  have paired := (tendsto_const_nhds (x := iteratedFDeriv ℝ degree (fun point : ℝ × ℝ => point) site)).prodMk_nhds
    (jets degree bound)
  apply (product.continuous.continuousAt.tendsto.comp paired).congr'
  exact Eventually.of_forall fun sample => (iteratedFDeriv_prodMk smoothId (smooth sample) (by simp)).symm

end Cartan.PlanarFieldTwoJetLimits

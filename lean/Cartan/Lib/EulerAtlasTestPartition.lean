import Cartan.Lib.ShortGraphFullAreaLinearForm

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.EulerAtlasTestPartition

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas PhysicalSchauderVariation
  PhysicalPolarJetPairing PhysicalSignedTube

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)} {height : Height dim}

theorem variation_congr {left right : Height dim} (agree : EqOn left right (centerSet dim center)) :
    fullFirstArea dim center normal height left = fullFirstArea dim center normal height right := by
  unfold fullFirstArea
  congr 1
  funext step
  have graphs : Round.graph (surface dim center) normal (height + step • left) =
      Round.graph (surface dim center) normal (height + step • right) := by
    unfold Round.graph
    apply congrArg (Set.preimage Subtype.val)
    apply image_congr
    intro point inside
    change Round.normalPoint _ _ (height point + step • left point) = Round.normalPoint _ _ (height point + step • right point)
    rw [agree inside]
  rw [graphs]

theorem partition_variation (tube : SignedTube dim center normal)
    (atlas : Atlas (dim + 4) (dim + 6) (centerSet dim center)) (regular : ContDiff ℝ 2 height)
    (short : inTube dim center height) (test : Height dim) (testReg : ContDiff ℝ 2 test) :
    (∑ index, fullFirstArea dim center normal height (fun point => (atlas.patch index).cutoff point * test point)) =
      fullFirstArea dim center normal height test := by
  let term := fun index (point : Vec (dim + 6)) => (atlas.patch index).cutoff point * test point
  have termReg (index) : ContDiff ℝ 2 (term index) :=
    ((atlas.patch index).cutoffRegular.of_le (by decide)).mul testReg
  let total : Height dim := ∑ index, term index
  have totalReg : ContDiff ℝ 2 total := by
    simpa only [total, ← Finset.sum_apply] using (ContDiff.sum (s := Finset.univ) (f := term) (fun index _ => termReg index))
  have agree : EqOn total test (centerSet dim center) := by
    intro point inside
    change (∑ index, term index) point = test point
    simp only [Finset.sum_apply, term, ← Finset.sum_mul, atlas.partition point inside, one_mul]
  obtain ⟨form, represents⟩ := ShortGraphFullAreaLinearForm.fullFirstArea_representation tube regular short
  have traceSum : trace total totalReg = ∑ index, trace (term index) (termReg index) := by
    ext1 point
    simp only [ContinuousMap.sum_apply]
    apply Prod.ext
    · change (∑ index, term index) point.val = _
      rw [Finset.sum_apply]
      exact (map_sum (LinearMap.fst ℝ ℝ (Vec (dim+6) →L[ℝ] ℝ)) (fun index => trace (term index) (termReg index) point) _).symm
    · change fderiv ℝ (∑ index, term index) point.val = _
      rw [fderiv_sum (fun index _ => (termReg index).differentiable (by decide) point.val)]
      exact (map_sum (LinearMap.snd ℝ ℝ (Vec (dim+6) →L[ℝ] ℝ)) (fun index => trace (term index) (termReg index) point) _).symm
  calc
    _ = ∑ index, form (trace (term index) (termReg index)) := Finset.sum_congr rfl fun index _ => represents _ _
    _ = form (trace total totalReg) := by rw [traceSum, map_sum]
    _ = fullFirstArea dim center normal height total := (represents _ _).symm
    _ = _ := variation_congr agree

end Cartan.EulerAtlasTestPartition

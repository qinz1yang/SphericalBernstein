import Cartan.Spec.folded_sharp_center_regular_ray_closure
import Cartan.Lib.FoldedPreparedRayDensity

noncomputable section

open Set Topology

namespace Cartan.Proof

open AngularCylinder FoldedSharpLevelCoordinates FoldedSharpDistanceCharts

private theorem center_slope_continuous {size : ℕ} {field : Point size → ℝ} {point : Point size}
    (smooth : ContDiffAt ℝ 1 field point) :
    ContinuousAt (fun site => length (grad field site)) point := by
  have time := (smooth.fderiv_right (m := 0) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((1, 0) : Point size)))
  have partialSpace : ContDiffAt ℝ 0
      (fun site : Point size => fderiv ℝ (fun vec => field (site.1, vec)) site.2) point := by
    apply ContDiffAt.fderiv (g := Prod.snd) (n := 1) _ contDiffAt_snd (by norm_num)
    exact smooth.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have space : ContDiffAt ℝ 0 (fun site : Point size => gradient (fun vec => field (site.1, vec)) site.2) point :=
    (InnerProductSpace.toDual ℝ (Vector size)).symm.contDiff.contDiffAt.comp _ partialSpace
  have projected : ContinuousAt (grad field) point :=
    (time.prodMk (space.sub ((contDiffAt_snd.inner ℝ space).smul contDiffAt_snd))).continuousAt
  exact ((projected.fst.mul projected.fst).add (projected.snd.inner projected.snd)).sqrt

theorem folded_sharp_center_regular_ray_closure : Cartan.Spec.folded_sharp_center_regular_ray_closure := by
  intro moving param _ tube rows caps sectionMap buffer height graph pres field valueBound slopeBound
    smooth estimate point inside unit
  have limit := FoldedPreparedRayDensity.unit_mem_closure tube caps buffer pres point inside unit
  have bounds (site : Point 6) (sample : site ∈ regularRays param sectionMap) :
      |field site| ≤ valueBound ∧ length (grad field site) ≤ slopeBound := by
    obtain ⟨logq, label, offset, rotation, valid, small, clock, placed⟩ := sample
    rcases site with ⟨time, angular⟩
    change angular = orbitRay sectionMap rotation logq label offset at placed
    subst angular
    by_cases positive : 0 < label
    · exact estimate logq label (by rwa [abs_of_pos positive] at valid) offset small false rotation time clock
    · have negValid : -label ∈ Ioo (0 : ℝ) (Real.pi / 6) := by
        rwa [abs_of_nonpos (le_of_not_gt positive)] at valid
      simpa only [↓reduceIte, neg_neg] using
        estimate logq (-label) negValid (-offset) (by simpa only [abs_neg] using small) true rotation time clock
  have localSmooth := smooth.contDiffAt (graph.tube_open.mem_nhds inside)
  exact ⟨ContinuousWithinAt.closure_le limit localSmooth.continuousAt.abs.continuousWithinAt
      continuousWithinAt_const (fun site sample => (bounds site sample).1),
    ContinuousWithinAt.closure_le limit (center_slope_continuous localSmooth).continuousWithinAt
      continuousWithinAt_const (fun site sample => (bounds site sample).2)⟩

end Cartan.Proof

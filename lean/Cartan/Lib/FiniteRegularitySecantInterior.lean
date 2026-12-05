import Cartan.Lib.PhysicalSecantUniformData

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology

namespace Cartan.FiniteRegularitySecantInterior

open DivergenceJets EllipticRegularity PhysicalSecantHessianLimit PhysicalSecantJetEquation
open PhysicalSecantUniformData SchauderCompactJetPullback

variable {dim : ℕ}

private theorem continuous_of_power_bound {Target : Type*} [NormedAddCommGroup Target]
    {domain : Set (Space dim)} {field : Space dim → Target} {cap exponent : ℝ} (positive : 0 < exponent)
    (control : ∀ left ∈ domain, ∀ right ∈ domain, ‖field left - field right‖ ≤ cap * ‖left - right‖ ^ exponent) :
    ContinuousOn field domain := by
  intro point member
  apply tendsto_iff_dist_tendsto_zero.mpr
  have continuous : ContinuousAt (fun other : Space dim => cap * ‖other - point‖ ^ exponent) point := by
    apply continuousAt_const.mul
    exact (continuousAt_id.sub continuousAt_const).norm.rpow_const (.inr positive.le)
  have limit : Tendsto (fun other : Space dim => cap * ‖other-point‖ ^ exponent) (𝓝[domain] point) (𝓝 0) := by
    simpa [Real.zero_rpow positive.ne'] using (continuous.continuousWithinAt (s := domain)).tendsto
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg ..) _ limit
  filter_upwards [self_mem_nhdsWithin] with other hm
  simpa only [dist_eq_norm] using control other hm point member

theorem second_interior (dimension : 1 ≤ dim) {exponent lower cap bound : ℝ}
    (positive : 0 < exponent) (small : exponent < 1) (lowerPos : 0 < lower) (capPos : 0 ≤ cap) (boundPos : 0 ≤ bound) :
    ∃ constant : ℝ, 0 ≤ constant ∧ ∀ (height : ℝ) (flux : Jet dim → Space dim) (source : Jet dim → ℝ)
      (graph : Space dim → ℝ), BoxData (jetBox dim height bound) lower cap flux source →
      ContDiffOn ℝ 2 graph (ball 0 2) → HolderJetBound (ball 0 2) 1 exponent bound graph →
      (∀ point ∈ ball 0 2, |graph point| ≤ height) →
      (∀ point ∈ ball 0 2, divergence flux graph point = source (firstJet graph point)) →
      HolderJetBound (ball 0 1) 2 exponent constant graph := by
  let radius : ℝ := 1/4
  have radPos : 0 < radius := by norm_num [radius]
  obtain ⟨localCap, locNonneg, estimate⟩ := ScalarSecantSchauder.interior_gradient_estimate dimension positive small lowerPos
    radPos (dataCap dim bound cap)
  let farCap := 2 * localCap / (radius / 2) ^ exponent
  let result := max bound (max localCap farCap)
  have boundLe : bound ≤ result := le_max_left ..
  have locLe : localCap ≤ result := (le_max_left ..).trans (le_max_right ..)
  have farLe : farCap ≤ result := (le_max_right ..).trans (le_max_right ..)
  refine ⟨result, boundPos.trans boundLe, ?_⟩
  intro height flux source graph data regular jets strip equation
  let box := jetBox dim height bound
  have convex : Convex ℝ box := (convex_closedBall ..).prod ((convex_Icc ..).prod (convex_closedBall ..))
  have member (point) (hm : point ∈ ball (0 : Space dim) 2) := firstJet_mem jets strip hm
  have nested : ball (0 : Space dim) 1 ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  apply second_jets_of_secants isOpen_ball (regular.mono nested) (boundPos.trans boundLe)
  · intro point hm
    exact (by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using jets.bounded 0 (by decide) point (nested hm) :
      |graph point| ≤ bound).trans boundLe
  · intro point hm
    exact (by simpa only [norm_iteratedFDeriv_one] using jets.bounded 1 le_rfl point (nested hm) :
      ‖fderiv ℝ graph point‖ ≤ bound).trans boundLe
  intro direction unit
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds radPos)] with step stepPos short
  change 0 < step at stepPos
  change step < radius at short
  let value := difference graph direction step
  let principal := PhysicalSecantJetEquation.principal flux graph direction step
  let force := forcing flux source graph direction step
  have localEstimate (center) (hm : center ∈ ball (0 : Space dim) 1) :
      (∀ point ∈ ball center (radius/2), ‖fderiv ℝ value point‖ ≤ localCap) ∧
      ∀ left ∈ ball center (radius/2), ∀ right ∈ ball center (radius/2),
        ‖fderiv ℝ value left - fderiv ℝ value right‖ ≤ localCap * ‖left-right‖ ^ exponent := by
    have inLarge (point) (inside : point ∈ ball center (2*radius)) (offset) (ho : offset ∈ Icc 0 step) :
        point + offset • direction ∈ ball (0 : Space dim) 2 := by
      have position : dist point 0 ≤ dist point center + dist center 0 := dist_triangle ..
      rw [mem_ball, dist_zero_right] at hm ⊢
      rw [mem_ball] at inside
      rw [dist_zero_right, dist_zero_right] at position
      apply (norm_add_le ..).trans_lt
      rw [norm_smul, Real.norm_of_nonneg ho.1, unit, mul_one]
      dsimp [radius] at short inside
      linarith [ho.2]
    have larger : ball center radius ⊆ ball center (2*radius) := ball_subset_ball (by linarith)
    have contained (point) (hp : point ∈ ball center radius) := inLarge point (larger hp)
    have atBase (point) (hp : point ∈ ball center (2*radius)) : point ∈ ball (0 : Space dim) 2 := by
      simpa using inLarge point hp 0 (left_mem_Icc.mpr stepPos.le)
    have stats := uniform_data positive small.le boundPos capPos data jets strip unit stepPos contained
    apply estimate center principal force value stats.1 stats.2.1 stats.2.2.1 stats.2.2.2.1 stats.2.2.2.2
    · exact ((regular.comp (contDiffOn_id.add contDiffOn_const) (fun point hp => inLarge point hp step (right_mem_Icc.mpr stepPos.le))).sub
        (regular.mono atBase)).const_smul step⁻¹
    · exact continuous_of_power_bound positive stats.2.2.1
    · exact continuous_of_power_bound positive stats.2.2.2.1
    · intro test testReg compact supported
      apply averaged_jet_weak isOpen_ball isOpen_ball stepPos contained regular
        (fun point hp => data.fluxRegular _ (member point hp)) (fun point hp => data.sourceRegular _ (member point hp)) _
        equation testReg compact supported
      intro point hp weight hw
      exact data.fluxRegular _ (PhysicalSecantCoefficientBounds.chord_mem convex (member _ (atBase point (larger hp)))
        (member _ (contained point hp step (right_mem_Icc.mpr stepPos.le))) hw)
  have normBound (point) (hp : point ∈ ball (0 : Space dim) 1) := (localEstimate point hp).1 point (mem_ball_self (half_pos radPos))
  refine ⟨fun point hp => (normBound point hp).trans locLe, ?_⟩
  intro left hl right hr
  by_cases close : dist right left < radius/2
  · exact ((localEstimate left hl).2 left (mem_ball_self (half_pos radPos)) right close).trans
      (mul_le_mul_of_nonneg_right locLe (Real.rpow_nonneg (norm_nonneg _) _))
  · have distance : radius/2 ≤ ‖left-right‖ := by simpa [← dist_eq_norm, dist_comm left right] using le_of_not_gt close
    have powerPos : 0 < (radius/2)^exponent := Real.rpow_pos_of_pos (half_pos radPos) _
    have powerLe := Real.rpow_le_rpow (half_pos radPos).le distance positive.le
    have farNonneg : 0 ≤ farCap := div_nonneg (mul_nonneg (by norm_num) locNonneg) powerPos.le
    calc
      _ ≤ ‖fderiv ℝ value left‖ + ‖fderiv ℝ value right‖ := norm_sub_le ..
      _ ≤ 2*localCap := by linarith [normBound left hl, normBound right hr]
      _ = farCap * (radius/2)^exponent := (div_mul_cancel₀ _ powerPos.ne').symm
      _ ≤ _ := mul_le_mul farLe powerLe powerPos.le (farNonneg.trans farLe)

end Cartan.FiniteRegularitySecantInterior

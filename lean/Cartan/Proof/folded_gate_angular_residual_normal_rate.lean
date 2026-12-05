import Cartan.Spec.folded_gate_angular_residual_normal_rate
import Cartan.Lib.FoldedMeridianNormalTraceFlow
import Cartan.Lib.FoldedMeridianResidualMotion

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open Round Folded SharpContinuation FoldedCenterPreparation FoldedGateNormalChart FoldedGateSpeedTransfer
open FoldedMeridianResidualMotion FoldedMeridianNormalTraceFlow MeridianNormalGraphKinematics
open MeridianResidualReparametrization Angular BindingTraceCoordinateJets BindingOrientedGraphTrace

attribute [local irreducible] roundSection physicalAngularGraph meridianPoint compactNormal

set_option maxHeartbeats 2000000 in
theorem folded_gate_angular_residual_normal_rate : Cartan.Spec.folded_gate_angular_residual_normal_rate := by
  intro roundLaw moving dim large
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube rows caps sectionMap buffer force forceData time map height solution jet normal signed alignment
      speed speedSmooth speedSigned angular angularSmooth represented beta label interiorSite vector length point
    let dim := size + 1
    have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < size+1 by omega)))
    have rowsReg (band) := (caps band).1
    let surface := range map
    let place := PhysicalGraphPlacement.meridian vector length
    let physical := physicalAngularGraph param sectionMap height
    let chart := uncurry physical ∘ coords
    let base := coords.symm (beta,label)
    let actual := fun arg : Parameter 2 => angularFamily param sectionMap height angular (arg.1,coords arg.2)
    let scalar := speed ∘ place ∘ chart
    let load := fun sample : Vec 4 => (1 - (time : ℝ)) * force (place sample)
    have baseInside : base ∈ domain := in_domain interiorSite
    have location : place (chart base) = point := rfl
    have bounded (clock angle : ℝ) (valid : angle ∈ labels) : |height clock angle| ≤ 1/2^18 :=
      (jet.1 _ _ valid).trans (by norm_num)
    have meridianReg := FoldedEndpointPrincipalMeridian.regular positive tube rowsReg buffer solution.smoothHeight bounded
    have asChart (site : Vec 2) (member : site ∈ domain) := FoldedEndpointPrincipalMeridian.immersed_graph positive tube rowsReg buffer
      solution.smoothHeight bounded (site := coords site) member
    have chartReg {site} (member : site ∈ domain) : ContDiffAt ℝ ∞ chart site :=
      (asChart site member).1.comp site coords.contDiff.contDiffAt
    have chartRank {site} (member : site ∈ domain) : Injective (fderiv ℝ chart site) := by
      rw [show chart = uncurry physical ∘ coords from rfl,
        fderiv_comp site ((asChart site member).1.differentiableAt (by simp)) coords.differentiableAt, ContinuousLinearEquiv.fderiv]
      exact (asChart site member).2.comp coords.injective
    have validLabel {site : Vec 2} (member : site ∈ domain) : (coords site).2 ∈ labels :=
      ⟨by linarith [member.2.1,Real.pi_pos], member.2.2.le⟩
    have memberAt {site : Vec 2} (hit : site ∈ domain) : place (chart site) ∈ inSpace surface :=
      meridian_mem positive tube rowsReg buffer solution hit.1 (validLabel hit) vector length
    have orient {site : Vec 2} (hit : site ∈ domain) : normal (place (chart site)) = place (chartNormal chart site) :=
      (alignment _ _ hit vector length).trans (congrArg place (chartNormal_slices (chartReg hit)))
    have unit {site : Vec 2} (hit : site ∈ domain) : ‖chartNormal chart site‖ = 1 := by
      obtain ⟨pat,hp⟩ := signed.closed.2.2 _ (memberAt hit)
      rw [← place.norm_map, ← orient hit]
      exact (signed.unit.2 _ pat hp).1
    have smoothA (amp : ℝ) {site : Vec 2} (hit : site ∈ domain) : ContDiffAt ℝ ∞ actual (amp,site) :=
      (family_smooth positive tube rowsReg buffer solution.smoothHeight angularSmooth (site := coords site) hit amp).comp
        (f := fun arg : Parameter 2 => (arg.1,coords arg.2)) (amp,site) (contDiffAt_fst.prodMk (coords.contDiff.contDiffAt.comp _ contDiffAt_snd))
    have center : slice actual 0 = chart := by funext site; simp [actual,slice,angularFamily,chart,physical,uncurry]
    have physicalUnit (amp : ℝ) {site : Vec 2} (hit : site ∈ domain) : ‖actual (amp,site)‖ = 1 :=
      FoldedEndpointGraphChart.unit_sample positive tube rowsReg buffer _ hit.1 (validLabel hit)
    have positionUnit {site : Vec 2} (hit : site ∈ domain) : ‖chart site‖ = 1 := center ▸ physicalUnit 0 hit
    have velocityEq {site : Vec 2} (hit : site ∈ domain) : ⟪velocity actual (0,site), chartNormal chart site⟫_ℝ = scalar site := by
      obtain ⟨vel,derivative,pair⟩ := represented_velocity positive tube buffer represented (site := coords site) hit.1 (validLabel hit) vector length
      have initial : velocity actual (0,site) = vel := derivative.deriv
      rw [initial, ← place.inner_map_map, ← orient hit]; exact pair
    have scalarReg {site : Vec 2} (hit : site ∈ domain) : ContDiffAt ℝ ∞ scalar site := by
      have reg : ∀ᶠ arg in 𝓝 ((0:ℝ),site), ContDiffAt ℝ ∞ actual arg := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (domain_open.mem_nhds hit)] with arg member
        exact smoothA arg.1 member
      exact ((velocity_smooth reg).inner ℝ (normal_reg (chartReg hit) (unit hit))).congr_of_eventuallyEq
        (eventually_of_mem (domain_open.mem_nhds hit) fun _ member => (velocityEq member).symm)
    obtain ⟨patch,here⟩ := signed.closed.2.2 _ (memberAt baseInside)
    refine ⟨patch,here,?_⟩
    have orbit (amp : ℝ) (site : ℝ × ℝ) (hit : interior site.1 site.2) :
        FoldedEndpointOrbitTangents.ContainsOrbit (RoundAreaTransport.displace normal (fun pos => amp * speed pos) '' inSpace surface)
          (normalMotion chart scalar (amp,coords.symm site)) := by
      intro other otherUnit rotation
      let foot := coords.symm site
      let origin := place (chart foot)
      have footIn : foot ∈ domain := in_domain hit
      obtain ⟨orth, effect⟩ := Polar.exists_axial_orthogonal vector other (length.trans otherUnit.symm)
      let motion := EquatorMeridianNormalCalculus.actionEquiv rotation orth
      have moved (sample : Vec 4) : motion (place sample) = act rotation 1 (meridianPoint other sample) := by
        change act rotation orth (meridianPoint vector sample) = _
        rw [FoldedOrbitSymmetries.act_meridian,effect]
      have mem : motion origin ∈ inSpace surface := by
        have preserves : motion '' inSpace surface = inSpace surface := signed.invariantImage rotation orth
        rw [← preserves]; exact mem_image_of_mem _ (memberAt footIn)
      refine ⟨motion origin, mem, ?_⟩
      have sameN : normal (motion origin) = motion (normal origin) := signed.rotated rotation orth origin (memberAt footIn)
      have sameV : speed (motion origin) = speed origin := speedSigned.1 rotation orth origin (memberAt footIn)
      rw [← moved]
      change Real.cos (amp * speed (motion origin)) • motion origin + Real.sin (amp * speed (motion origin)) • normal (motion origin) =
        motion (place (Real.cos (amp * scalar foot) • chart foot + Real.sin (amp * scalar foot) • chartNormal chart foot))
      rw [sameN,sameV,orient footIn,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
      rfl
    have sample := meridianReg beta label interiorSite
    have ax : 0 < chart base 2 := sample.2.2.2.1
    have gaps : ∀ idx, 0 < gap (chart base).ofLp idx := sample.2.2.2.2
    have compare := trace_agrees signed.closed signed.unit speedSmooth length (fun _ => chartReg) (fun _ => scalarReg)
      (fun _ => positionUnit) (fun _ => unit) baseInside (chartRank baseInside) ax gaps (orient baseInside) rfl orbit here
    have jrate := roundLaw (dim+4) (by omega) surface normal signed.unit point patch here (speed ∘ patch.chart) (speedSmooth point patch here)
    let jac := jacobi patch.chart patch.base (normal point) (speed ∘ patch.chart)
    let forceRate := (fderiv ℝ force point) (speed point • normal point)
    have traceRate : HasDerivAt (fun amp => (physicalGeometry dim (slices (slice (normalMotion chart scalar) amp)) (base 0) (base 1)).trace) jac 0 :=
      jrate.congr_of_eventuallyEq compare
    have posRate : HasDerivAt (fun amp => place (normalMotion chart scalar (amp,base))) (speed point • normal point) 0 := by
      have raw := place.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (angle_rate (chart base) (chartNormal chart base) (scalar base))
      change HasDerivAt _ (place (scalar base • chartNormal chart base)) 0 at raw
      rw [map_smul, ← orient baseInside] at raw
      exact raw
    have forceDiff := (forceData.1.differentiable (by simp) point).hasFDerivAt.comp_hasDerivAt_of_eq 0 posRate
      (show point = place (normalMotion chart scalar (0,base)) by simp [normalMotion,normalPoint,location])
    have normalRate : HasDerivAt (fun amp => residual dim load (slice (normalMotion chart scalar) amp) base)
        (jac - (1 - (time : ℝ)) * forceRate) 0 := traceRate.sub (forceDiff.const_mul (1 - (time : ℝ)))
    have stationary {site} (hit : site ∈ domain) : residual dim load chart site = 0 :=
      sub_eq_zero.mpr (solution.trace _ _ hit vector length)
    exact normal_transfer domain_open (fun amp _ => smoothA amp) (fun amp _ => physicalUnit amp) center (fun _ => chartRank)
      (fun _ => unit) (fun _ => velocityEq) (fun _ => stationary) baseInside
      (((forceData.1.differentiable (by simp) _).comp _ place.toContinuousLinearMap.differentiableAt).const_mul _) (fun idx => (gaps idx).ne') ax.ne' normalRate

end Cartan.Proof

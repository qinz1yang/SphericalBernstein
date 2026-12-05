import Cartan.Lib.FoldedContactGram
import Cartan.Lib.FoldedContactFrameCalculus
import Cartan.Lib.SquarePerturbedInverseChart

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Cartan.FoldedContactRegularFrame

open FoldedContactGram FoldedContactFrameCalculus

theorem of_regular {points : Field (Vec 3)} {site : ℝ × ℝ} (param : ℝ)
    (smooth : ContDiffAt ℝ 2 (Function.uncurry points) site)
    (unit : ∀ᶠ arg in 𝓝 site, ‖points arg.1 arg.2‖ = 1)
    (immersed : derivAxis 1 points site.1 site.2 ≠ 0) : Frame points param site.1 site.2 := by
  let vel := derivAxis 0 points
  let ang := derivAxis 1 points
  let nor := sliceNormal points
  let point := points site.1 site.2
  let normal := nor site.1 site.2
  let raw := ang site.1 site.2
  let along := tangent points site.1 site.2
  let rate := timeRate param site.1
  let sl := measureSlice points param site.1 site.2
  have hp : ‖point‖ = 1 := unit.self_of_nhds
  have hlen : 0 < sl.length := norm_pos_iff.mpr immersed
  have he : ‖along‖ = 1 := NormedSpace.norm_normalize_eq_one_iff.mpr immersed
  have angularPoint : raw = sl.length • along := (NormedSpace.norm_smul_normalize raw).symm
  have ps := smooth.differentiableAt (by decide)
  have pz : ⟪point, raw⟫_ℝ = 0 := unit_partial ps unit 1
  have pe : ⟪point, along⟫_ℝ = 0 := by
    change ⟪point, ‖raw‖⁻¹ • raw⟫_ℝ = 0
    rw [real_inner_smul_right, pz, mul_zero]
  have pn : ⟪point, normal⟫_ℝ = 0 := (normal_perps point raw).1
  have ne : ⟪normal, along⟫_ℝ = 0 := ShortMeridianFrame.normal_orthogonal point raw
  have crossNe : crossVec point raw ≠ 0 := norm_ne_zero_iff.mp ((cross_norm hp pz).trans_ne hlen.ne')
  have hn : ‖normal‖ = 1 := NormedSpace.norm_normalize_eq_one_iff.mpr crossNe
  have angSmooth : ContDiffAt ℝ 1 (Function.uncurry ang) site := CylinderInteriorPartialJets.axis_regular 1 smooth
  have velSmooth : ContDiffAt ℝ 1 (Function.uncurry vel) site := CylinderInteriorPartialJets.axis_regular 0 smooth
  have crossSmooth : ContDiffAt ℝ 1 (fun arg : ℝ × ℝ => crossVec (points arg.1 arg.2) (ang arg.1 arg.2)) site :=
    SquarePerturbedInverseChart.cross_regular (smooth.of_le (by decide)) angSmooth
  have normalSmooth : ContDiffAt ℝ 1 (Function.uncurry nor) site :=
    SquareRoundSpatialModel.direction_regular crossSmooth crossNe
  have ns := normalSmooth.differentiableAt one_ne_zero
  have nUnit : ∀ᶠ arg in 𝓝 site, ‖nor arg.1 arg.2‖ = 1 := by
    filter_upwards [crossSmooth.continuousAt.eventually_ne crossNe] with arg h
    exact NormedSpace.norm_normalize_eq_one_iff.mpr h
  have pointNor := fun axis => inner_partial_const ps ns
    (value := 0) (Eventually.of_forall fun arg => (normal_perps (points arg.1 arg.2) (ang arg.1 arg.2)).1) axis
  have angNor := fun axis => inner_partial_const (angSmooth.differentiableAt one_ne_zero) ns
    (value := 0) (Eventually.of_forall fun arg => (normal_perps (points arg.1 arg.2) (ang arg.1 arg.2)).2) axis
  have expand := frame_expand point normal along
  have expansion (vec : Vec 3) := expand vec hp hn he pn pe ne
  let normalZ := derivAxis 1 nor site.1 site.2
  have pNz : ⟪point, normalZ⟫_ℝ = 0 := by
    have eqn := pointNor 1
    change ⟪point, normalZ⟫_ℝ + ⟪raw, normal⟫_ℝ = 0 at eqn
    simpa only [show ⟪raw, normal⟫_ℝ = 0 from (normal_perps point raw).2, add_zero] using eqn
  have nNz : ⟪normal, normalZ⟫_ℝ = 0 := unit_partial ns nUnit 1
  have eNz : ⟪along, normalZ⟫_ℝ = -sl.curv 0 * sl.length := by
    have eqn := angNor 1
    change ⟪raw, normalZ⟫_ℝ + ⟪derivAxis 1 ang site.1 site.2, normal⟫_ℝ = 0 at eqn
    rw [angularPoint, real_inner_smul_left] at eqn
    change _ = -(⟪derivAxis 1 ang site.1 site.2, normal⟫_ℝ / sl.length ^ 2) * sl.length
    field_simp [hlen.ne']
    linear_combination eqn
  have angularNormal : normalZ = (-sl.curv 0 * sl.length) • along := by
    simpa only [pNz, nNz, eNz, zero_smul, zero_add] using expansion normalZ
  let velocity := rate • vel site.1 site.2
  have pV : ⟪point, velocity⟫_ℝ = 0 := by
    simp only [velocity, point, vel, real_inner_smul_right, unit_partial ps unit 0, mul_zero]
  have nV : ⟪normal, velocity⟫_ℝ = sl.speed := real_inner_comm ..
  have eV : ⟪along, velocity⟫_ℝ = sl.drift * sl.length := by
    change _ = (⟪velocity, raw⟫_ℝ / sl.length ^ 2) * sl.length
    rw [angularPoint, real_inner_smul_right velocity along, real_inner_comm along velocity]
    field_simp [hlen.ne']
  have timePoint : velocity = sl.speed • normal + (sl.drift * sl.length) • along := by
    simpa only [pV, nV, eV, zero_smul, zero_add] using expansion velocity
  let normalS := rate • derivAxis 0 nor site.1 site.2
  have pNs : ⟪point, normalS⟫_ℝ = -sl.speed := by
    have eqn := pointNor 0
    change ⟪point, derivAxis 0 nor site.1 site.2⟫_ℝ + ⟪vel site.1 site.2, normal⟫_ℝ = 0 at eqn
    change ⟪point, rate • derivAxis 0 nor site.1 site.2⟫_ℝ = -⟪rate • vel site.1 site.2, normal⟫_ℝ
    rw [real_inner_smul_right, real_inner_smul_left]
    linear_combination rate * eqn
  have nNs : ⟪normal, normalS⟫_ℝ = 0 := by
    change ⟪nor site.1 site.2, rate • derivAxis 0 nor site.1 site.2⟫_ℝ = 0
    rw [real_inner_smul_right, unit_partial ns nUnit 0, mul_zero]
  have eNs : ⟪along, normalS⟫_ℝ = -(speedRate points param site.1 site.2 / sl.length) -
      sl.curv 0 * sl.drift * sl.length := by
    let mixed := derivAxis 0 ang site.1 site.2
    have eqn := angNor 0
    change ⟪raw, derivAxis 0 nor site.1 site.2⟫_ℝ + ⟪mixed, normal⟫_ℝ = 0 at eqn
    rw [angularPoint, real_inner_smul_left] at eqn
    let fixedVel := fun xx zz => rate • vel xx zz
    have vd : DifferentiableAt ℝ (Function.uncurry fixedVel) site :=
      (velSmooth.differentiableAt one_ne_zero).const_smul rate
    have dv := inner_partial vd ns 1
    have velZ : derivAxis 1 fixedVel site.1 site.2 = rate • mixed := by
      have line : DifferentiableAt ℝ (vel site.1) site.2 :=
        (velSmooth.differentiableAt one_ne_zero).comp (f := fun z : ℝ => (site.1,z)) site.2 (by fun_prop)
      exact (line.hasDerivAt.const_smul rate).deriv.trans (congrArg (rate • ·) (mixed_eq 1 0 smooth))
    change speedRate points param site.1 site.2 = ⟪velocity, normalZ⟫_ℝ +
      ⟪derivAxis 1 fixedVel site.1 site.2, normal⟫_ℝ at dv
    rw [angularNormal, velZ, real_inner_smul_right velocity along, real_inner_smul_left mixed normal,
      real_inner_comm along velocity, eV] at dv
    rw [show ⟪along, normalS⟫_ℝ = rate * ⟪along, derivAxis 0 nor site.1 site.2⟫_ℝ from real_inner_smul_right ..]
    rw [dv]
    field_simp [hlen.ne']
    linear_combination rate * eqn
  refine ⟨hp, hn, he, pn, pe, ne, ps, ns, hlen, angularPoint, angularNormal, timePoint, ?_⟩
  simpa only [pNs, nNs, eNs, zero_smul, add_zero] using expansion normalS

end Cartan.FoldedContactRegularFrame

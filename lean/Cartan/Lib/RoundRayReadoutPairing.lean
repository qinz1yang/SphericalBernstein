import Cartan.Lib.NormalGraphJacobi
import Cartan.Lib.RoundPatchFieldExtension
import Cartan.Lib.RoundPatchNormalLine

noncomputable section

open Set Filter Function Topology Asymptotics
open scoped ContDiff InnerProductSpace NNReal

namespace Cartan.RoundRayReadoutPairing

open Round

theorem normal_pair_ne_zero {dim : ℕ} {surface : Set (Sphere (dim + 1))}
    {normal : Vec (dim + 2) → Vec (dim + 2)} (unit : UnitNormal dim (inSpace surface) normal)
    {path : ℝ → Vec (dim + 2)} {amount : ℝ} {velocity : Vec (dim + 2)}
    (rate : HasDerivAt path velocity amount) (sphere : ∀ᶠ step in 𝓝 amount, ‖path step‖ = 1)
    {patch : Patch dim (dim + 2)} (valid : patch.At (inSpace surface) (path amount))
    {readout : Vec (dim + 2) → ℝ} {constant : ℝ≥0} {region : Set (Vec (dim + 2))}
    (near : region ∈ 𝓝 (path amount)) (lip : LipschitzOnWith constant readout region)
    (vanishes : ∀ᶠ point in 𝓝[inSpace surface] (path amount), readout point = 0)
    (reads : ∀ᶠ step in 𝓝 amount, readout (path step) = step - amount) :
    ⟪velocity, normal (path amount)⟫_ℝ ≠ 0 := by
  intro orthogonal
  obtain ⟨domain, member, parametrizes⟩ := valid.2
  have data : NormalTube.IsNormalChart (inSpace surface) normal patch.chart domain :=
    ⟨parametrizes, by rintro _ ⟨point, _, rfl⟩; exact mem_sphere_zero_iff_norm.mp point.property, unit⟩
  have square : (fun step => ⟪path step, path step⟫_ℝ) =ᶠ[𝓝 amount] fun _ => (1 : ℝ) :=
    sphere.mono fun _ eqn => by simp [eqn]
  have radial := (rate.inner ℝ rate).unique ((hasDerivAt_const amount 1).congr_of_eventuallyEq square)
  rw [real_inner_comm (path amount) velocity] at radial
  have tangent := data.eq_tangentPart member velocity
    (by rw [valid.1, real_inner_comm (path amount) velocity]; linarith only [radial]) (valid.1.symm ▸ orthogonal)
  let vector := ∑ index, tangentCoeffs patch.chart patch.base velocity index • axis index
  have hit : fderiv ℝ patch.chart patch.base vector = velocity := by
    calc
      _ = tangentPart patch.chart patch.base velocity := by simp only [vector, map_sum, map_smul, tangentPart, first]
      _ = velocity := tangent.symm
  let line := fun step : ℝ => patch.base + (step - amount) • vector
  have base : line amount = patch.base := by simp [line]
  have lineRate : HasDerivAt line vector amount := by
    simpa [line] using (((hasDerivAt_id amount).sub_const amount).smul_const vector).const_add patch.base
  have chartRate : HasDerivAt (patch.chart ∘ line) velocity amount := by
    rw [← hit]
    apply HasFDerivAt.comp_hasDerivAt
    · rw [base]; exact (valid.smoothAt.differentiableAt (by simp)).hasFDerivAt
    · exact lineRate
  have value : (patch.chart ∘ line) amount = path amount := by rw [comp_apply, base, valid.1]
  have small := (rate.sub chartRate).isLittleO
  simp only [Pi.sub_apply, value, sub_self, smul_zero, sub_zero] at small
  have tends : Tendsto (patch.chart ∘ line) (𝓝 amount) (𝓝[inSpace surface] (path amount)) := by
    rw [← PatchFieldExtension.map_chart_nhds valid]
    exact (tendsto_map.comp (base ▸ lineRate.continuousAt.tendsto))
  have estimate : (fun step => step - amount) =O[𝓝 amount] (fun step => path step - (patch.chart ∘ line) step) := by
    apply isBigO_iff.mpr ⟨(constant : ℝ), ?_⟩
    filter_upwards [reads, rate.continuousAt.tendsto.eventually near, tends.eventually vanishes,
      (tends.mono_right nhdsWithin_le_nhds).eventually near] with step equal inPath zero inChart
    simpa only [dist_eq_norm, equal, zero, sub_zero] using lip.dist_le_mul _ inPath _ inChart
  have bad : HasDerivAt id (0 : ℝ) amount := by
    apply HasDerivAt.of_isLittleO
    simpa only [id_eq, smul_zero, sub_zero] using estimate.trans_isLittleO small
  exact zero_ne_one (bad.unique (hasDerivAt_id _))

theorem smoothAlong_comp {dim amb : ℕ} {surface : Set (Vec amb)}
    {Base Target : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target] {field : Vec amb → Target}
    (regular : Regular dim surface) (fieldSmooth : SmoothAlong dim surface field)
    {graph : Base → Vec amb} {base : Base} (smooth : ContDiffAt ℝ ∞ graph base)
    (member : ∀ᶠ site in 𝓝 base, graph site ∈ surface) : ContDiffAt ℝ ∞ (field ∘ graph) base := by
  obtain ⟨patch, valid⟩ := regular _ member.self_of_nhds
  obtain ⟨ambient, ambientSmooth, equal⟩ := PatchFieldExtension.exists_smooth_extension valid (fieldSmooth _ _ valid)
  have near := tendsto_nhdsWithin_iff.mpr ⟨smooth.continuousAt.tendsto, member⟩
  exact (ambientSmooth.comp base smooth).congr_of_eventuallyEq (near.eventually equal.symm)

end Cartan.RoundRayReadoutPairing

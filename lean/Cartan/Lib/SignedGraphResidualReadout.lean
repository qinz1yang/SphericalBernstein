import Cartan.Lib.SignedNormalHolderChart
import Cartan.Lib.NormalGraphJacobi
import Cartan.Lib.RoundPatchLocalRetraction
import Cartan.Lib.RoundSecondDerivativeRules

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.SignedGraphResidualReadout

open Round SignedNormalHolderChart FoldedGateNormalChart PhysicalHolderJetBounds

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))}
  {normal : Vec (dim + 6) → Vec (dim + 6)} {force : Vec (dim + 6) → ℝ}

def reading (patch : Patch (dim + 4) (dim + 6)) (normal : Vec (dim + 6) → Vec (dim + 6))
    (force : Vec (dim + 6) → ℝ) (clock : ℝ) (field : Vec (dim + 6) → ℝ) : ℝ :=
  graphTrace patch.chart (normal ∘ patch.chart) (field ∘ patch.chart) patch.base -
    (1 - clock) * force (normalPoint (patch.chart patch.base) (normal (patch.chart patch.base))
      (field (patch.chart patch.base)))

theorem graphTrace_germ {size amb : ℕ} {chart normals : Vec size → Vec amb} {base : Vec size}
    {left right : Vec size → ℝ} (same : left =ᶠ[𝓝 base] right) :
    graphTrace chart normals left base = graphTrace chart normals right base := by
  have graph : graphChart chart normals left =ᶠ[𝓝 base] graphChart chart normals right :=
    same.mono fun _ equal => congrArg (normalPoint _ _) equal
  have firsts := funext (PatchJets.first_congr graph)
  have seconds := funext fun row => funext (PatchJets.second_congr graph row)
  have forms (vec : Vec amb) : secondForm (graphChart chart normals left) base vec =
      secondForm (graphChart chart normals right) base vec := by
    ext row col
    simp only [secondForm, seconds]
  simp only [graphTrace, graphNormal, mean, shape, forms, NormalTube.metric_congr firsts,
    NormalTube.tangentPart_congr firsts, same.eq_of_nhds]

theorem reading_congr {patch : Patch (dim + 4) (dim + 6)} {point : Vec (dim + 6)}
    (here : patch.At (inSpace surface) point) {first second : Vec (dim + 6) → ℝ}
    (agree : EqOn first second (inSpace surface)) (clock : ℝ) :
    reading patch normal force clock first = reading patch normal force clock second := by
  have germ : first ∘ patch.chart =ᶠ[𝓝 patch.base] second ∘ patch.chart :=
    here.locally_mem.mono fun _ member => agree member
  simp only [reading, graphTrace_germ germ, agree here.locally_mem.self_of_nhds]

theorem signedOn_congr (hyp : SignedHypersurface dim surface normal) {left right : Vec (dim + 6) → ℝ}
    (agree : EqOn left right (inSpace surface)) (signed : SignedOn dim surface right) :
    SignedOn dim surface left := by
  constructor
  · intro rot orth point member
    have moved : act rot orth point ∈ inSpace surface := by
      change _ ∈ Subtype.val '' surface
      rw [← hyp.invariantImage rot orth]
      exact mem_image_of_mem _ member
    rw [agree moved, agree member, signed.1 _ _ _ member]
  · rintro _ ⟨point, member, rfl⟩
    have orig : (point : Vec (dim + 6)) ∈ inSpace surface := mem_image_of_mem _ member
    have moved : reflection dim point.val ∈ inSpace surface :=
      ⟨sigma point, hyp.reflectedImage ▸ mem_image_of_mem _ member, rfl⟩
    rw [agree moved, agree orig, signed.2 _ orig]

theorem section_zero_iff (collar : Collar dim surface) {order : ℕ} (sectionValue : collar.sections order) :
    sectionValue = 0 ↔ ∀ point ∈ inSpace surface, collar.rep sectionValue point = 0 := by
  constructor
  · rintro rfl point member
    rfl
  · intro vanish
    apply Subtype.ext
    apply PhysicalHolderAmbient.contDiffHolderSpace_ext
    intro point
    change collar.rep sectionValue point = 0
    calc
      _ = collar.cutoff point * collar.rep sectionValue (collar.foot point) := sectionValue.property.2 point
      _ = 0 := ?_
    by_cases zero : collar.cutoff point = 0
    · rw [zero, zero_mul]
    · rw [vanish _ (collar.maps (collar.inside (subset_tsupport _ zero))), mul_zero]

theorem zero_test (hyp : SignedHypersurface dim surface normal) (collar : Collar dim surface)
    (time : unitInterval) (height : collar.sections 2) (result : collar.sections 0)
    (represents : ∀ point (patch : Patch (dim + 4) (dim + 6)), patch.At (inSpace surface) point →
      collar.rep result point = reading patch normal force time (collar.rep height))
    (offset : Vec (dim + 6) → ℝ) (agree : EqOn offset (collar.rep height) (inSpace surface)) :
    result = 0 ↔ SignedEquation dim surface normal force time offset := by
  rw [section_zero_iff]
  constructor
  · intro vanish
    refine ⟨signedOn_congr hyp agree height.property.1, ?_⟩
    intro point patch here
    have member : point ∈ inSpace surface := here.1 ▸ here.locally_mem.self_of_nhds
    have zero := ((reading_congr here agree (time : ℝ)).trans (represents point patch here).symm).trans (vanish point member)
    simpa only [reading, here.1, sub_eq_zero] using zero
  · intro equation point member
    obtain ⟨patch, here⟩ := hyp.closed.2.2 point member
    rw [represents point patch here, ← reading_congr here agree, reading, here.1, equation.2 point patch here, sub_self]

theorem reading_rate (hyp : SignedHypersurface dim surface normal) (smoothForce : ContDiff ℝ ∞ force)
    {patch : Patch (dim + 4) (dim + 6)} {point : Vec (dim + 6)} (here : patch.At (inSpace surface) point)
    (clock : ℝ) {speed : Vec (dim + 6) → ℝ} (smoothSpeed : ContDiffAt ℝ 2 (speed ∘ patch.chart) patch.base) :
    HasDerivAt (fun step : ℝ => reading patch normal force clock (step • speed))
      (jacobi patch.chart patch.base (normal point) (speed ∘ patch.chart) -
        (1 - clock) * (fderiv ℝ force point) (speed point • normal point)) 0 := by
  obtain ⟨base, domain, member, param⟩ := here
  subst point
  let point := patch.chart patch.base
  have chartData : NormalTube.IsNormalChart (inSpace surface) normal patch.chart domain :=
    ⟨param, fun _ ⟨site, _, eq⟩ => eq ▸ mem_sphere_zero_iff_norm.mp site.property, hyp.unit⟩
  have trace := chartData.hasDerivAt_graphTrace member smoothSpeed
  have angle : HasDerivAt (fun step : ℝ => step * speed point) (speed point) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (speed point)
  have ray : HasDerivAt (fun step : ℝ => normalPoint point (normal point) (step * speed point))
      (speed point • normal point) 0 := by
    simpa [normalPoint, Pi.add_def] using (angle.cos.smul_const point).add (angle.sin.smul_const (normal point))
  have atZero : normalPoint point (normal point) (0 * speed point) = point := by simp [normalPoint]
  have load := (atZero.symm ▸ (smoothForce.differentiable (by simp) point).hasFDerivAt :
      HasFDerivAt force (fderiv ℝ force point) (normalPoint point (normal point) (0 * speed point))).comp_hasDerivAt 0 ray
  exact trace.sub (load.const_mul (1 - clock))

theorem jacobi_of_readings (hyp : SignedHypersurface dim surface normal) (smoothForce : ContDiff ℝ ∞ force)
    (collar : Collar dim surface) (time : unitInterval) (residual : ℝ × collar.sections 2 → collar.sections 0)
    (regular : ContDiffAt ℝ 1 residual ((time : ℝ), 0))
    (reads : ∀ᶠ pair in 𝓝 ((time : ℝ), (0 : collar.sections 2)),
      ∀ point (patch : Patch (dim+4) (dim+6)), patch.At (inSpace surface) point →
        collar.rep (residual pair) point = reading patch normal force pair.1 (collar.rep pair.2)) :
    JacobiAction collar normal force time ((fderiv ℝ residual ((time : ℝ), 0)).comp
      (ContinuousLinearMap.inr ℝ ℝ (collar.sections 2))) := by
  intro height point patch here
  let path (step : ℝ) : ℝ × collar.sections 2 := ((time : ℝ), step • height)
  have rate : HasDerivAt path (0, height) 0 := by
    simpa [path] using (hasDerivAt_const 0 (time : ℝ)).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const height)
  have atBase : path 0 = ((time : ℝ), 0) := by simp [path]
  let observe := (evaluation (order := 0) point).comp (collar.sections 0).subtypeL
  have measured := observe.hasFDerivAt.comp_hasDerivAt 0
    (((atBase.symm ▸ regular.differentiableAt_one).hasFDerivAt).comp_hasDerivAt 0 rate)
  have along := rate.continuousAt.tendsto.eventually (atBase.symm ▸ reads)
  have hs : ContDiffAt ℝ 2 (collar.rep height ∘ patch.chart) patch.base :=
    (contDiffOn_univ.mp (jetBound_norm height.val).regular).contDiffAt.comp _ (here.smoothAt.of_le (by simp))
  have physical := reading_rate hyp smoothForce here (time : ℝ) hs
  have same : (observe ∘ residual ∘ path) =ᶠ[𝓝 0]
      (fun step : ℝ => reading patch normal force time (step • collar.rep height)) :=
    along.mono fun step value => value point patch here
  change observe ((fderiv ℝ residual ((time : ℝ), 0)) (0, height)) = _
  simpa only [atBase] using measured.unique (physical.congr_of_eventuallyEq same)

end Cartan.SignedGraphResidualReadout

import Cartan.Lib.FoldedOuterAngularTransversality
import Cartan.Lib.CompactScalarFootPerturbation
import Cartan.Lib.FoldedDoubledRaySamples

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Cartan.FoldedOuterMeridianRoots

open Folded SharpContinuation FoldedCenterPreparation AngularCylinder FoldedDoubledRayAtlas
  FoldedLiftedGraphSamples FoldedOuterAngularTransversality FoldedOuterRoundDistance

abbrev Plane := ℝ × ℝ

def site (param : ℝ) (point : Plane) : Point 5 := (stripTime param point.1, sourceDirection 1 point.2)

def sample {dim : ℕ} (axis : Vec dim) (param : ℝ) (ray : RayMap) (pair : Plane × ℝ) : Vec (dim + 6) :=
  placement axis ray (site param pair.1, pair.2)

theorem site_smooth {param : ℝ} (positive : 0 < param) : ContDiff ℝ ∞ (site param) := by
  unfold site sourceDirection FoldedBindingDisk.rotatedMatrix
  simp only [FoldedGraphDiagonal.rotate_one, LinearIsometryEquiv.symm_apply_apply]
  apply ContDiff.prodMk
  · simp only [stripTime, ite_eq_right positive.ne']
    exact Real.contDiff_arsinh.comp (contDiff_fst.div_const _)
  · apply PiLp.contDiff_toLp.comp
    apply contDiff_pi.mpr
    intro index
    fin_cases index <;> dsimp <;> fun_prop

theorem site_mem (param : ℝ) (point : Plane) : site param point ∈ puncturedBase :=
  FoldedDoubledRaySamples.source_ne_zero 1 point.2

theorem sample_smooth {dim : ℕ} (axis : Vec dim) {param : ℝ} (positive : 0 < param)
    {sectionMap ray} (forward : Forward param sectionMap ray) : ContDiff ℝ ∞ (sample axis param ray) := by
  apply contDiff_iff_contDiffAt.mpr
  intro pair
  exact (placement_smooth axis forward (site_mem param pair.1) pair.2).comp pair
    (((site_smooth positive).contDiffAt.comp pair contDiffAt_fst).prodMk contDiffAt_snd)

theorem sample_unit {dim : ℕ} {axis : Vec dim} (unit : ‖axis‖ = 1) (param : ℝ) {ray : RayMap}
    (coords : Coordinates ray) (point : Plane) {amount : ℝ} (small : |amount| < 1/2^22) :
    ‖sample axis param ray (point, amount)‖ = 1 := FoldedOuterRaySamples.location_unit unit
      (unit_reads coords (NormedSpace.norm_normalize (site_mem param point)) (site param point).1 amount small).2.1 _

theorem center_read {dim : ℕ} {height : Field ℝ} {lift : Point 5 → ℝ}
    (positive : 0 < parameter dim) (values : HeightValues (parameter dim) height lift)
    (logq label : ℝ) (valid : label ∈ labels) : lift (site (parameter dim) (Real.exp logq, label)) = height logq label := by
  simpa only [site, one_smul] using values.regular logq label valid 1 _
    (abs_of_pos (BindingLevelPhysicalSamples.strip_positive positive logq)) 1 zero_lt_one

def restrictChart {dim : ℕ} {base : Set (Sphere (dim + 5))} {normal width} (reader : Reader base normal width)
    {axis : Vec dim} {param : ℝ} (positive : 0 < param) (widthPos : 0 < width) {ray : RayMap}
    {sectionMap : Field (Vec 4)} (forward : Forward param sectionMap ray) {lift : Point 5 → ℝ}
    (info : ∀ point ∈ puncturedBase, placement axis ray (point, lift point) ∈ Round.inSpace base ∧
      equation reader axis ray (point, lift point) = 0 ∧
      deriv (fun amount => equation reader axis ray (point, amount)) (lift point) ≠ 0 ∧ ContDiffAt ℝ ∞ lift point) :
    CompactScalarFootPerturbation.Chart Plane (Vec (dim + 6)) (Round.inSpace base) := by
  let place := sample axis param ray
  have reg : ContDiff ℝ ∞ place := sample_smooth axis positive forward
  let center := lift ∘ site param
  let dom := place ⁻¹' reader.domain
  have opened : IsOpen dom := reader.opened.preimage reg.continuous
  have cs : ContDiff ℝ ∞ center := contDiff_iff_contDiffAt.mpr fun point =>
    ((info _ (site_mem param point)).2.2.2).comp point (site_smooth positive).contDiffAt
  have inDom (point : Plane) : (point, center point) ∈ dom :=
    (reader.at_base widthPos (info _ (site_mem param point)).1).1
  let mass := reader.distance ∘ place
  have ms : ContDiffOn ℝ ∞ mass dom := reader.smoothDistance.comp reg.contDiffOn fun _ member => member
  refine ⟨univ, isOpen_univ, center, cs.contDiffOn, dom, opened, fun point _ => inDom point,
    reader.foot ∘ place, mass, reader.smoothFoot.comp reg.contDiffOn (fun _ member => member), ms,
    (fun _ member => reader.foot_mem member), (fun point _ => (info _ (site_mem param point)).2.1), ?_⟩
  intro point _
  have ds := ((ms.contDiffAt (opened.mem_nhds (inDom point))).differentiableAt (by simp)).hasFDerivAt
  have line := ds.comp_hasDerivAt (center point) ((hasDerivAt_const (center point) point).prodMk (hasDerivAt_id _))
  exact line.deriv ▸ (info _ (site_mem param point)).2.2.1

theorem short_jet {dim : ℕ} {base : Set (Sphere (dim + 5))} {offset : Vec (dim + 6) → ℝ} {radius : ℝ}
    (short : FoldedGateNormalChart.SmallJet dim base 2 radius offset) {foot : Vec (dim + 6)}
    (inside : foot ∈ Round.inSpace base) : |offset foot| < radius ∧ ‖fderiv ℝ offset foot‖ < radius := by
  constructor
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using short 0 (by decide) _ inside
  · simpa only [norm_iteratedFDeriv_one] using short 1 (by decide) _ inside

theorem compact_roots {dim : ℕ} {moving : MovingData} {rows : BandRows} {height : Field ℝ}
    {base : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)} (positive : 0 < parameter dim)
    (tube : BufferedTube moving (parameter dim)) (cap : SmoothCapRows (fittedRows moving (parameter dim)) rows)
    (buffer : SectionBuffer (roundSection moving rows))
    (present : FoldedShortAngularCover.Presentation dim (roundSection moving rows) base height)
    (surface : FoldedGateNormalChart.SignedHypersurface dim base normal) {axis : Vec dim} (unit : ‖axis‖ = 1) :
    ∃ ray, Forward (parameter dim) (roundSection moving rows) ray ∧ (∃ _coords : Coordinates ray,
    ∃ lift, HeightValues (parameter dim) height lift ∧ LocallyLipschitzOn puncturedBase lift ∧
    let center := lift ∘ site (parameter dim); ContDiff ℝ ∞ center ∧
      (∀ logq label, label ∈ labels → center (Real.exp logq, label) = height logq label) ∧
      ∀ (compact : Set Plane), IsCompact compact → ∀ tolerance > (0 : ℝ),
      ∃ width > (0 : ℝ), width < tolerance ∧ ∃ radius > (0 : ℝ), ∀ offset : Vec (dim + 6) → ℝ,
      ContDiff ℝ ∞ offset → FoldedGateNormalChart.SmallJet dim base 2 radius offset →
      ∃ root : Plane → ℝ, ∀ point ∈ compact, |root point - center point| < width ∧
        ContDiffAt ℝ ∞ root point ∧ ‖fderiv ℝ root point - fderiv ℝ center point‖ < tolerance ∧
        ∀ amount, |amount - center point| ≤ width → |amount| < 1/2^22 →
          (sample axis (parameter dim) ray (point, amount) ∈ Round.inSpace (Round.graph base normal offset) ↔
            amount = root point)) := by
  obtain ⟨ray, forward, coords, lift, values, lip, depth, depthPos, reader, charts⟩ :=
    base_chart positive tube cap buffer present surface
  let chart := restrictChart reader positive depthPos forward (charts axis unit)
  refine ⟨ray, forward, coords, lift, values, lip, contDiffOn_univ.mp chart.smoothCenter,
    center_read positive values, ?_⟩
  intro compact hc tolerance tolPos
  obtain ⟨width, widthPos, close, radius, radiusPos, stable⟩ :=
    CompactScalarFootPerturbation.stable chart hc (subset_univ compact) tolPos
  refine ⟨width, widthPos, close, min radius depth, lt_min radiusPos depthPos, ?_⟩
  intro offset smooth small
  obtain ⟨root, roots⟩ := stable offset smooth (fun _ inside =>
    let both := short_jet small inside
    ⟨both.1.trans_le (min_le_left ..), both.2.trans_le (min_le_left ..)⟩)
  refine ⟨root, fun point member => ?_⟩
  obtain ⟨near, onDomain, zero, rootS, jets, only⟩ := roots point member
  refine ⟨near, rootS, jets, fun amount dist band => ?_⟩
  let placed := sample axis (parameter dim) ray (point, amount)
  let target : Sphere (dim+5) := ⟨placed, mem_sphere_zero_iff_norm.mpr (sample_unit unit _ coords point band)⟩
  have short (foot) (inside : foot ∈ Round.inSpace base) := (short_jet small inside).1.trans_le (min_le_right ..)
  constructor
  · rintro ⟨actual, inGraph, eqn⟩
    obtain ⟨original, inside, rep⟩ := inGraph
    have reads := reader.reads original inside _ (short _ inside)
    apply only amount dist
    change reader.distance placed - offset (reader.foot placed) = 0
    have placedEq : placed = Round.normalPoint original (normal original) (offset original) := eqn.symm.trans rep.symm
    rw [placedEq, reads.2.1, reads.2.2, sub_self]
  · rintro rfl
    refine ⟨target, (reader.graph_iff short target onDomain).2 (sub_eq_zero.mp zero), rfl⟩

end Cartan.FoldedOuterMeridianRoots

import Cartan.Lib.PhysicalOrderedStereoChart
import Cartan.Lib.CompactImmersionNormalChord

noncomputable section

open Set Filter Metric Manifold
open scoped Topology InnerProductSpace ContDiff Matrix.Norms.Frobenius

namespace Cartan.PhysicalOrderedLocalChord

open PhysicalOrderedStereoChart PhysicalOrderedPairReduction PhysicalSectionDistanceSupport
  PhysicalTubeTransfer FoldedNormalSectionSamples PhysicalChamberJets FoldedNormalSectionAlgebra

abbrev positiveDomain := latitudes ×ˢ positiveLabels

theorem positive_subset : positiveDomain ⊆ domain := fun _ hp =>
  ⟨hp.1, ⟨by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩⟩

theorem positive_closure : closure PhysicalChamberForms.chamber = positiveDomain := by
  simp only [PhysicalChamberForms.chamber, closure_prod_eq, closure_Ioo (show (0:ℝ) ≠ Real.pi / 2 by positivity),
    closure_Ioo (show (0:ℝ) ≠ Real.pi / 6 by positivity), positiveDomain, latitudes, positiveLabels]

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {base : Parametrization dim} {normal : AmbientField dim}

private theorem normal_rate {Source Target : Type*} [NormedAddCommGroup Source] [NormedSpace ℝ Source]
    [NormedAddCommGroup Target] [InnerProductSpace ℝ Target] {p n : Source → Target} {x : Source}
    (ps : ContDiffAt ℝ 4 p x) (ns : DifferentiableAt ℝ n x) (v : Source)
    (perp : ∀ᶠ y in 𝓝 x, ⟪n y, fderiv ℝ p y v⟫_ℝ = 0) :
    ⟪fderiv ℝ n x v, fderiv ℝ p x v⟫_ℝ = -⟪n x, fderiv ℝ (fderiv ℝ p) x v v⟫_ℝ := by
  let ev := ContinuousLinearMap.apply ℝ Target v
  have deriv := ev.hasFDerivAt.comp x ((ps.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have germ : (fun y => ⟪n y, (ev ∘ fderiv ℝ p) y⟫_ℝ) =ᶠ[𝓝 x] fun _ => 0 := perp
  have eqn := fderiv_inner_apply ℝ ns deriv.differentiableAt v
  rw [germ.fderiv_eq, (hasFDerivAt_const (0:ℝ) x).fderiv, deriv.fderiv] at eqn
  change 0 = ⟪n x, fderiv ℝ (fderiv ℝ p) x v v⟫_ℝ + ⟪fderiv ℝ n x v, fderiv ℝ p x v⟫_ℝ at eqn
  linarith

private theorem polar_rate (frame : BaseFrame dim center base normal) (bounds : baseBounds dim center)
    {site : ℝ × ℝ} (member : interior site.1 site.2) :
    Function.Injective (fderiv ℝ (point center) site) ∧ ∀ v,
      |⟪fderiv ℝ (normalAt center) site v, fderiv ℝ (point center) site v⟫_ℝ| ≤
        (acceleration dim - 1) * ‖fderiv ℝ (point center) site v‖ ^ 2 := by
  let field : Field (Vec 4) := fun b z => (physicalFrame center b z).1
  let tan := fderiv ℝ (point center) site
  let hess := fderiv ℝ (fderiv ℝ (point center)) site
  obtain ⟨ps, ns, pu, nu, orth, perp⟩ := section_data frame.toNormalEmbedding frame.pointSamples frame.normalSamples member
  have pd := ps.differentiableAt (by norm_num)
  have nd := ns.differentiableAt (by norm_num)
  have near : ∀ᶠ z : ℝ × ℝ in 𝓝 site, interior z.1 z.2 := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show site ∈ PhysicalChamberForms.chamber from member)
  have data := fun {z : ℝ × ℝ} (hz : interior z.1 z.2) => section_data frame.toNormalEmbedding frame.pointSamples frame.normalSamples hz
  have radial (v : ℝ × ℝ) : ⟪tan v, point center site⟫_ℝ = 0 := by
    have germ : (fun z => ⟪point center z, point center z⟫_ℝ) =ᶠ[𝓝 site] fun _ => 1 := near.mono fun z hz => by simp [(data hz).2.2.1]
    have he := fderiv_inner_apply ℝ pd pd v
    rw [germ.fderiv_eq, (hasFDerivAt_const (1:ℝ) site).fderiv] at he
    change 0 = ⟪point center site, tan v⟫_ℝ + ⟪tan v, point center site⟫_ℝ at he
    linarith only [he, real_inner_comm (point center site) (tan v)]
  let geom := physicalGeometry dim field site.1 site.2
  have av (i : Fin 2) : derivAxis i field site.1 site.2 = tan (axis i) := axis_eq_fderiv (field := field) pd i
  have hv (i j : Fin 2) : derivAxis i (derivAxis j field) site.1 site.2 = hess (axis i) (axis j) := second_axis_eq (field := field) ps i j
  have gram : geom.metric = Matrix.gram ℝ (fun i => tan (axis i)) := by ext i j; exact congrArg₂ (inner ℝ) (av i) (av j)
  have form : geom.secondForm = Matrix.of (fun i j => ⟪hess (axis i) (axis j), compactNormal field site.1 site.2⟫_ℝ) := by
    ext i j; exact congrArg (fun w => ⟪w, compactNormal field site.1 site.2⟫_ℝ) (hv i j)
  obtain ⟨positive, upper, lower, _⟩ := bounds.2.2.2 _ _ member
  have posGram : geom.metric.PosDef := positive
  refine ⟨injective_of_gram (gram ▸ posGram), fun v => ?_⟩
  have sign := compact_sign (points := field) (normalAt center site) pu nu orth (fun i => by rw [av]; exact radial _)
    (fun i => by rw [av]; exact (real_inner_comm ..).trans (perp _)) positive
  have estimate : |quadratic geom.secondForm (coefficients v)| ≤ (if dim = 4 then 14 else 16) * quadratic geom.metric (coefficients v) := abs_quadratic lower upper _
  rw [gram, gram_eval, form, hessian_eval] at estimate
  have rate := normal_rate ps nd v (near.mono fun z hz => (data hz).2.2.2.2.2 v)
  rw [rate, abs_neg, real_inner_comm (hess v v) (normalAt center site)]
  have coeff : acceleration dim - 1 = (if dim = 4 then 14 else 16) := by dsimp [acceleration]; split <;> norm_num
  rw [coeff]
  rcases sign with eq | eq <;> simpa only [eq, inner_neg_right, abs_neg] using estimate

private theorem regular_chart_shape (frame : BaseFrame dim center base normal) (bounds : baseBounds dim center)
    {site : ℝ × ℝ} (member : interior site.1 site.2) (v : ℝ × ℝ) :
    |⟪nor base normal (chartCoord site), fderiv ℝ (fderiv ℝ (pos base)) (chartCoord site) v v⟫_ℝ| ≤
      (acceleration dim - 1) * ‖fderiv ℝ (pos base) (chartCoord site) v‖ ^ 2 := by
  have compacts := PhysicalChamberOrbitSigns.mem_box (pair := site) member
  have sm := smooth_maps frame
  have coord := (coord_smooth compacts).differentiableAt (by norm_num)
  let lift := PhysicalOrderedStereoChart.lift dim
  have near : ∀ᶠ z : ℝ × ℝ in 𝓝 site, interior z.1 z.2 := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show site ∈ PhysicalChamberForms.chamber from member)
  have jet {original : (ℝ × ℝ) → Vec 4} {chart : (ℝ × ℝ) → Vec (dim+6)} (df : DifferentiableAt ℝ chart (chartCoord site))
      (dr : DifferentiableAt ℝ original site) (eqn : chart ∘ chartCoord =ᶠ[𝓝 site] lift ∘ original) (vel : ℝ × ℝ) :
      fderiv ℝ chart (chartCoord site) (fderiv ℝ chartCoord site vel) = lift (fderiv ℝ original site vel) := by
    have equality := eqn.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp site df coord] at equality
    exact DFunLike.congr_fun (equality.trans (lift.toContinuousLinearMap.hasFDerivAt.comp site dr.hasFDerivAt).fderiv) vel
  have regs := section_data frame.toNormalEmbedding frame.pointSamples frame.normalSamples member
  have jp := jet (sm.1.differentiable (by norm_num) _) (regs.1.differentiableAt (by norm_num)) (near.mono fun z hz => (chart_samples frame (PhysicalChamberOrbitSigns.mem_box hz)).1)
  have jn := jet (sm.2.differentiable (by norm_num) _) (regs.2.1.differentiableAt (by norm_num)) (near.mono fun z hz => (chart_samples frame (PhysicalChamberOrbitSigns.mem_box hz)).2)
  have rate := polar_rate frame bounds member
  have inject : Function.Injective (fderiv ℝ chartCoord site) := by
    intro a b eq
    exact rate.1 (lift.injective ((jp a).symm.trans ((congrArg _ eq).trans (jp b))))
  have surj : Function.Surjective (fderiv ℝ chartCoord site) := (LinearMap.injective_iff_surjective (f := (fderiv ℝ chartCoord site).toLinearMap)).mp inject
  obtain ⟨vel, rfl⟩ := surj v
  have dn := normal_rate sm.1.contDiffAt (sm.2.differentiable (by norm_num) (chartCoord site)) (fderiv ℝ chartCoord site vel)
    (Eventually.of_forall fun z => (chart_differential frame z).2 _)
  have absEq := congrArg abs dn
  rw [abs_neg] at absEq
  rw [← absEq, jp, jn, lift.inner_map_map, lift.norm_map]
  exact rate.2 vel

theorem chart_shape (frame : BaseFrame dim center base normal) (bounds : baseBounds dim center)
    {site : ℝ × ℝ} (member : site ∈ positiveDomain) (v : ℝ × ℝ) :
    |⟪nor base normal (chartCoord site), fderiv ℝ (fderiv ℝ (pos base)) (chartCoord site) v v⟫_ℝ| ≤
      (acceleration dim - 1) * ‖fderiv ℝ (pos base) (chartCoord site) v‖ ^ 2 := by
  have sm := smooth_maps frame
  let sites := chartCoord '' positiveDomain
  have mem : chartCoord site ∈ closure (chartCoord '' PhysicalChamberForms.chamber) := by
    apply mem_closure_image (coord_smooth (positive_subset member)).continuousAt
    rwa [positive_closure]
  have openBound := fun {v : ℝ × ℝ} {p : ℝ × ℝ} (hp : p ∈ PhysicalChamberForms.chamber) => regular_chart_shape frame bounds hp v
  refine closure_minimal (s := chartCoord '' PhysicalChamberForms.chamber) (t := {x | |⟪nor base normal x, fderiv ℝ (fderiv ℝ (pos base)) x v v⟫_ℝ| ≤
    (acceleration dim - 1) * ‖fderiv ℝ (pos base) x v‖ ^ 2}) ?_ ?_ mem
  · rintro _ ⟨p, hp, rfl⟩; exact openBound hp
  · have hc := (sm.1.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)
    have tc := sm.1.continuous_fderiv (by norm_num)
    have nc := sm.2.continuous
    apply isClosed_le <;> fun_prop

private theorem inverse_width {Space : Type*} [MetricSpace Space] {Target : Type*} [MetricSpace Target]
    {sites : Set Space} (compact : IsCompact sites) {point : Space → Target} (cont : Continuous point)
    (one : Function.Injective point) {eps : ℝ} (pos : 0 < eps) :
    ∃ width > 0, ∀ x ∈ sites, ∀ y ∈ sites, dist (point x) (point y) < width → dist x y < eps := by
  let bad := (sites ×ˢ sites) ∩ {p : Space × Space | eps ≤ dist p.1 p.2}
  have cb : IsCompact bad := (compact.prod compact).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  by_cases hb : bad.Nonempty
  · obtain ⟨p, hp, mini⟩ := cb.exists_isMinOn hb (f := fun p => dist (point p.1) (point p.2)) ((cont.comp continuous_fst).dist (cont.comp continuous_snd)).continuousOn
    have diff : p.1 ≠ p.2 := by intro eq; have h : eps ≤ dist p.1 p.2 := hp.2; rw [eq, dist_self] at h; linarith
    refine ⟨_, dist_pos.mpr (fun eq => diff (one eq)), fun x hx y hy close => ?_⟩
    by_contra! far
    exact (not_lt_of_ge (isMinOn_iff.mp mini (x,y) ⟨⟨hx,hy⟩, far⟩)) close
  · exact ⟨1, zero_lt_one, fun x hx y hy _ => lt_of_not_ge (fun h => hb ⟨(x,y), ⟨hx,hy⟩, h⟩)⟩

def localBound (dim : ℕ) : ℝ := acceleration dim - 1/2

theorem positive_chords (frame : BaseFrame dim center base normal) (bounds : baseBounds dim center) :
    ∃ width > 0, ∀ p ∈ positiveDomain, ∀ q ∈ domain, dist (point center p) (point center q) < width →
      2 * |⟪normalAt center p, point center q - point center p⟫_ℝ| ≤ localBound dim * ‖point center q - point center p‖ ^ 2 := by
  let sites := chartCoord '' positiveDomain
  have cc : ContinuousOn chartCoord domain := fun _ hm => (coord_smooth hm).continuousAt.continuousWithinAt
  have cp : IsCompact sites := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (cc.mono positive_subset)
  have small : 0 ≤ acceleration dim - 1 := by dsimp [acceleration]; split <;> norm_num
  have reg := smooth_maps frame
  obtain ⟨eps, he, chord⟩ := CompactImmersionNormalChord.uniform_chord cp (reg.1.of_le (by norm_num)) reg.2.continuous
    (fun x _ => (chart_differential frame x).1) (fun x _ => (chart_differential frame x).2) small
    (show acceleration dim - 1 < localBound dim by unfold localBound; linarith)
    (fun _ ⟨p,hp,eq⟩ v => eq ▸ chart_shape frame bounds hp v)
  obtain ⟨width,hw,inv⟩ := inverse_width ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn cc) reg.1.continuous (pos_injective frame) he
  refine ⟨width,hw, fun p hp q hq d => ?_⟩
  have ps := chart_samples frame (positive_subset hp)
  have qs := chart_samples frame hq
  have close := inv _ ⟨p,positive_subset hp,rfl⟩ _ ⟨q,hq,rfl⟩ (by rw [ps.1, qs.1, LinearIsometry.dist_map]; exact d)
  have bound := chord _ ⟨p,hp,rfl⟩ _ close
  rw [ps.1, ps.2, qs.1, ← map_sub, LinearIsometry.inner_map_map, LinearIsometry.norm_map] at bound
  exact bound

end Cartan.PhysicalOrderedLocalChord

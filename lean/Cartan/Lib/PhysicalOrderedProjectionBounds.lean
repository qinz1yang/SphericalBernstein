import Cartan.Lib.PhysicalOrderedLocalChord
import Cartan.Lib.PhysicalOrderedCriticalPlane

noncomputable section

open Set Filter Metric Manifold
open scoped Topology InnerProductSpace ContDiff Matrix.Norms.Frobenius

namespace Cartan.PhysicalOrderedProjectionBounds

open PhysicalOrderedStereoChart PhysicalOrderedPairReduction PhysicalSectionDistanceSupport PhysicalTubeTransfer
  PhysicalOrderedLocalChord PhysicalBaseIntrinsicTravel LocalProjectionContinuation FoldedNormalOrbitComparison

abbrev unitAt (c : PhysicalCenter) (p : ℝ × ℝ) := (frameAt c p).2
abbrev chamberCenters := {v : Vec 4 | ordered v}

private theorem gap_add_smul (first last : Vec 4) (a b : ℝ) (index : Fin 3) :
    gap (a • first + b • last).ofLp index = a * gap first.ofLp index + b * gap last.ofLp index := by
  fin_cases index <;> simp [gap] <;> ring

theorem convex_centers : Convex ℝ chamberCenters := by
  intro first hf last hl a b ha hb _
  obtain ⟨fg,fa⟩ := (ordered_iff _).mp hf
  obtain ⟨lg,la⟩ := (ordered_iff _).mp hl
  apply (ordered_iff _).mpr
  refine ⟨fun index => ?_, add_nonneg (mul_nonneg ha fa) (mul_nonneg hb la)⟩
  rw [gap_add_smul]; exact add_nonneg (mul_nonneg ha (fg _)) (mul_nonneg hb (lg _))

theorem closed_centers : IsClosed chamberCenters := by
  have closedGap (index : Fin 3) : IsClosed {v : Vec 4 | 0 ≤ gap v.ofLp index} := by
    apply isClosed_le continuous_const
    fin_cases index <;> simp [gap] <;> fun_prop
  have eq : chamberCenters = (⋂ i : Fin 3, {v : Vec 4 | 0 ≤ gap v.ofLp i}) ∩ {v | 0 ≤ v 2} := by ext; simp [chamberCenters, ordered_iff]
  rw [eq]; exact (isClosed_iInter closedGap).inter (isClosed_le continuous_const (by fun_prop))

private theorem smul_ordered {v : Vec 4} (hv : ordered v) {a : ℝ} (ha : 0 ≤ a) : ordered (a • v) := by
  apply (ordered_iff _).mpr
  obtain ⟨gaps,ax⟩ := (ordered_iff v).mp hv
  refine ⟨fun i => ?_, mul_nonneg ha ax⟩
  simpa using (show 0 ≤ gap (a • v + (0 : ℝ) • v).ofLp i by rw [gap_add_smul]; simpa using mul_nonneg ha (gaps i))

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {base : Parametrization dim} {normal : AmbientField dim}

theorem offset_ordered (bounds : baseBounds dim center) (frame : BaseFrame dim center base normal)
    {p : ℝ × ℝ} (hp : p ∈ positiveDomain) {sign : ℝ} (hs : sign = 1 ∨ sign = -1) :
    ordered (position center p + (sign / 48) • unitAt center p) := by
  obtain ⟨points, vectors, ps, ns, both⟩ := PhysicalBaseMeridianRestriction.section_extension frame
  let field := fun p => points p + (sign/48) • vectors p
  have cont : Continuous field := by
    have cp := ps.continuous
    have cn := ns.continuous
    dsimp only [field]; fun_prop
  have eqn {p : ℝ × ℝ} (hp : p ∈ domain) : field p = position center p + (sign/48) • unitAt center p := by
    exact congrArg (fun pair : Vec 4 × Vec 4 => pair.1 + (sign/48) • pair.2) (both p hp)
  have regular : PhysicalChamberForms.chamber ⊆ field ⁻¹' chamberCenters := by
    intro site member
    have h := (FoldedNormalSectionEstimate.regular_estimate bounds frame.toNormalEmbedding frame.pointSamples frame.normalSamples member).1
    change orderedPair 48 (position center site) (unitAt center site) at h
    change ordered (field site)
    rw [eqn (PhysicalChamberOrbitSigns.mem_box member)]
    rcases hs with rfl | rfl
    · simpa [smul_add, smul_smul] using smul_ordered h.1 (a := 1/48) (by norm_num)
    · have signEq (v : Vec 4) : (-1 / 48 : ℝ) • v = -((1/48 : ℝ) • v) := by rw [← neg_smul]; norm_num
      rw [signEq, ← sub_eq_add_neg]
      simpa [smul_sub, smul_smul] using smul_ordered h.2 (a := 1/48) (by norm_num)
  rw [← eqn (positive_subset hp)]
  exact closure_minimal regular (closed_centers.preimage cont) (positive_closure.symm ▸ hp)

theorem units (frame : BaseFrame dim center base normal) {p : ℝ × ℝ} (hp : p ∈ domain) :
    ‖position center p‖ = 1 ∧ ‖unitAt center p‖ = 1 ∧ ⟪position center p,unitAt center p⟫_ℝ = 0 := by
  let src := PhysicalSectionRealization.sourceFoot dim p
  let lift := PhysicalOrderedStereoChart.lift dim
  have pv : (base src).val = lift (position center p) := frame.pointSamples _ hp.1 _ hp.2 1 _ (PhysicalSectionRealization.sectionAxis_unit dim) _ rfl
  have nv : normal (base src).val = lift (unitAt center p) := frame.normalSamples _ hp.1 _ hp.2 1 _ (PhysicalSectionRealization.sectionAxis_unit dim) _ rfl
  have hu := mem_sphere_zero_iff_norm.mp (base src).property
  have hn := frame.unit (base src).val ⟨_, ⟨src,rfl⟩,rfl⟩
  rw [nv, pv, lift.inner_map_map, lift.norm_map] at hn
  exact ⟨by simpa only [pv,lift.norm_map] using hu, hn⟩

def ChordWidth (dim : ℕ) (center : PhysicalCenter) (width : ℝ) :=
  ∀ p ∈ domain, ∀ q ∈ domain, dist (position center p) (position center q) < width →
    2 * |⟪unitAt center p, position center q - position center p⟫_ℝ| ≤ localBound dim * ‖position center q - position center p‖ ^ 2

theorem signed_chords (bounds : baseBounds dim center) (frame : BaseFrame dim center base normal) :
    ∃ width > 0, ChordWidth dim center width := by
  obtain ⟨width,hw,positive⟩ := positive_chords frame bounds
  refine ⟨width,hw,fun p hp q hq hd => ?_⟩
  by_cases pos : 0 ≤ p.2
  · exact positive p ⟨hp.1,pos,hp.2.2⟩ q hq hd
  let flip (arg : ℝ × ℝ) := (arg.1, -arg.2)
  let mirror : Vec 4 →ₗᵢ[ℝ] Vec 4 := { toFun := FoldedLabelReflection.mirror, map_add' := FoldedLabelReflection.mirror_add, map_smul' := FoldedLabelReflection.mirror_smul, norm_map' := FoldedLabelReflection.norm_mirror }
  have pp (arg : ℝ × ℝ) : position center (flip arg) = mirror (position center arg) := congrArg Prod.fst (FoldedLabelReflection.frame_neg _ _ _ _ _)
  have nn (arg : ℝ × ℝ) : unitAt center (flip arg) = -mirror (unitAt center arg) := congrArg Prod.snd (FoldedLabelReflection.frame_neg _ _ _ _ _)
  have fp : flip p ∈ positiveDomain := ⟨hp.1, neg_nonneg.mpr (le_of_not_ge pos), by change -p.2 ≤ _; linarith [hp.2.1]⟩
  have fq : flip q ∈ domain := ⟨hq.1, ⟨by change _ ≤ -q.2; linarith [hq.2.2], by change -q.2 ≤ _; linarith [hq.2.1]⟩⟩
  have hd' : dist (position center (flip p)) (position center (flip q)) < width := by rwa [pp,pp,mirror.dist_map]
  have estimate := positive _ fp _ fq hd'
  change 2 * |⟪unitAt center (flip p), position center (flip q) - position center (flip p)⟫_ℝ| ≤ localBound dim * ‖position center (flip q) - position center (flip p)‖ ^ 2 at estimate
  simpa only [pp, nn, ← map_sub, inner_neg_left, abs_neg, LinearIsometry.inner_map_map, LinearIsometry.norm_map] using estimate

theorem square_difference (target p q : Vec 4) : square target q - square target p =
    ‖q-p‖ ^ 2 - 2 * ⟪target-p,q-p⟫_ℝ := by
  simp only [square, dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm target q, real_inner_comm target p, real_inner_comm p q]; ring

private theorem budget (dim : ℕ) {a b : ℝ} (small : a^2 + b^2 ≤ (1 / acceleration dim)^2) :
    |a| + localBound dim * |b| ≤ 99/100 := by
  have hb : 0 ≤ localBound dim := by dsimp [localBound, acceleration]; split <;> norm_num
  have cs : (|a| + localBound dim * |b|)^2 ≤ (1 + (localBound dim)^2) * (a^2+b^2) := by
    rw [← sq_abs a, ← sq_abs b]; nlinarith only [sq_nonneg (localBound dim * |a| - |b|)]
  have hs := mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 1+(localBound dim)^2)
  have num : (1 + localBound dim ^ 2) * (1 / acceleration dim)^2 ≤ (99/100 : ℝ)^2 := by dsimp [localBound, acceleration]; split <;> norm_num
  exact (sq_le_sq₀ (add_nonneg (abs_nonneg _) (mul_nonneg hb (abs_nonneg _))) (by norm_num)).mp (cs.trans (hs.trans num))

theorem projection_growth (bounds : baseBounds dim center) (frame : BaseFrame dim center base normal)
    {width : ℝ} (hw : 0 < width) (localChord : ChordWidth dim center width) :
    Growth (orderedImage center) chamberCenters (1 / acceleration dim) width (1/100) := by
  refine ⟨compact_image frame, hw, by norm_num, ?_⟩
  intro target p q ht near qmem close
  obtain ⟨site, hsite, rfl⟩ := near.mem
  obtain ⟨other, ho, rfl⟩ := qmem
  let P := position center site
  let Q := position center other
  let N := unitAt center site
  let D := Q-P
  let C := target-P
  let a := ⟪P,C⟫_ℝ
  let b := ⟪N,C⟫_ℝ
  have expan : C = a • P + b • N := PhysicalOrderedCriticalPlane.critical_expansion bounds frame hsite ht near.minimizes
  obtain ⟨pu,nu,orth⟩ := units frame hsite
  have qu := (units frame ho).1
  change ‖P‖ = 1 at pu
  change ‖N‖ = 1 at nu
  change ‖Q‖ = 1 at qu
  change ⟪P,N⟫_ℝ = 0 at orth
  have coeff : ‖C‖^2 = a^2 + b^2 := by rw [expan, norm_add_sq_real]; simp [norm_smul, Real.norm_eq_abs, pu, nu, real_inner_smul_right, real_inner_smul_left, orth, sq_abs]
  have rad := near.near
  change dist P target ≤ _ at rad
  rw [dist_comm,dist_eq_norm] at rad
  have nearSq : ‖C‖ ^ 2 ≤ (1 / acceleration dim)^2 := (sq_le_sq₀ (norm_nonneg _) (one_div_nonneg.mpr (acceleration_pos dim).le)).mpr rad
  have size := budget dim (coeff ▸ nearSq)
  have radial : 2 * ⟪P,D⟫_ℝ = -‖D‖^2 := by
    dsimp only [D]; rw [inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq, pu, qu, real_inner_comm P Q]; ring
  have radialAbs := congrArg abs radial
  norm_num [abs_mul, abs_of_nonneg (sq_nonneg ‖D‖)] at radialAbs
  have ch : 2 * |⟪N,D⟫_ℝ| ≤ localBound dim * ‖D‖^2 := localChord site hsite other ho close
  have proj : 2 * ⟪C,D⟫_ℝ ≤ (99/100) * ‖D‖^2 := by
    rw [expan,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    have ab1 := le_abs_self (a * ⟪P,D⟫_ℝ)
    have ab2 := le_abs_self (b * ⟪N,D⟫_ℝ)
    rw [abs_mul] at ab1 ab2
    nlinarith only [ab1, ab2, congrArg (|a| * ·) radialAbs, mul_le_mul_of_nonneg_left ch (abs_nonneg b), mul_le_mul_of_nonneg_right size (sq_nonneg ‖D‖)]
  change 1 / 100 * dist P Q ^ 2 ≤ square target Q - square target P
  rw [square_difference, dist_comm, dist_eq_norm]
  change 1 / 100 * ‖D‖ ^ 2 ≤ ‖D‖ ^ 2 - 2 * ⟪C,D⟫_ℝ
  linarith

theorem offset_local_min (frame : BaseFrame dim center base normal) {width : ℝ}
    (hw : 0 < width) (localChord : ChordWidth dim center width)
    {p : ℝ × ℝ} (hp : p ∈ domain) {sign : ℝ} (hs : |sign| = 1) :
    IsLocalMinOn (square (position center p + (sign/48) • unitAt center p)) (orderedImage center) (position center p) := by
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨width, hw, ?_⟩
  rintro _ ⟨close,⟨q,hq,rfl⟩⟩
  let P := position center p
  let Q := position center q
  let D := Q-P
  let N := unitAt center p
  let target := P + (sign/48) • N
  change square target P ≤ square target Q
  apply sub_nonneg.mp
  rw [square_difference]
  have subeq : target-P = (sign/48) • N := add_sub_cancel_left ..
  rw [subeq,real_inner_smul_left]
  have bound := localChord p hp q hq (by rwa [dist_comm])
  change 2 * |⟪N,D⟫_ℝ| ≤ localBound dim * ‖D‖^2 at bound
  have coeff : localBound dim ≤ 48 := by dsimp [localBound, acceleration]; split <;> norm_num
  have h := le_abs_self (sign * ⟪N,D⟫_ℝ)
  rw [abs_mul,hs,one_mul] at h
  change 0 ≤ ‖D‖^2 - 2 * (sign / 48 * ⟪N,D⟫_ℝ)
  nlinarith only [h,bound,mul_le_mul_of_nonneg_right coeff (sq_nonneg ‖D‖)]

end Cartan.PhysicalOrderedProjectionBounds

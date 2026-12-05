import Cartan.Lib.PhysicalSectionRealization
import Cartan.Lib.CompactSphereChordComparison
import Cartan.Lib.PolarSectionReordering
import Cartan.Lib.PolarOrthogonalActions

noncomputable section

open Set Metric
open scoped Matrix Matrix.Norms.Frobenius

namespace Cartan.PhysicalChamberOrbitChords

open PhysicalSignedTube PhysicalSectionRealization

def box := Icc (0 : ℝ) (Real.pi / 2) ×ˢ Icc (-(Real.pi / 6)) (Real.pi / 6)

def reference (pair : ℝ × ℝ) : Vec 4 :=
  !₂[Real.sin pair.1 * Real.cos pair.2, Real.sin pair.1 * Real.sin pair.2, Real.cos pair.1, 0]

abbrev Rotation := Matrix.specialOrthogonalGroup (Fin 3) ℝ

def block (rotation : Rotation) (coord : Vec 4) : traceFree :=
  conjugate rotation (frame !₂[coord 0, coord 1, 0, 0, 0])

def source {dim : ℕ} (rotation : Rotation) (unit : Vec dim) (coord : Vec 4) : Vec (dim + 5) :=
  (split dim 5).symm (WithLp.toLp 2 (coord 2 • unit, frame.symm (block rotation coord)))

def placed {dim : ℕ} (rotation : Rotation) (unit : Vec dim) (coord : Vec 4) :=
  act rotation 1 (Folded.meridianPoint unit coord)

theorem placed_blocks {dim : ℕ} (rotation : Rotation) (unit : Vec dim) (coord : Vec 4) :
    placed rotation unit coord = (coordinates dim).symm
      (WithLp.toLp 2 (coord 2 • unit, WithLp.toLp 2 (block rotation coord, coord 3))) := by
  simp [placed, act, Folded.meridianPoint, block]

theorem source_norm {dim : ℕ} (rotation : Rotation) {unit : Vec dim} (isUnit : ‖unit‖ = 1) (pair : ℝ × ℝ) :
    ‖source rotation unit (reference pair)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [source, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  change ‖reference pair 2 • unit‖ ^ 2 + ‖frame.symm (block rotation (reference pair))‖ ^ 2 = 1 ^ 2
  rw [norm_smul, isUnit, mul_one, frame.symm.norm_map, block, Polar.norm_polar_conjugate, frame.norm_map,
    EuclideanSpace.real_norm_sq_eq]
  norm_num [reference, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  linear_combination Real.sin pair.1 ^ 2 * Real.sin_sq_add_cos_sq pair.2 + Real.sin_sq_add_cos_sq pair.1

theorem source_dist_sq {dim : ℕ} (first second : Rotation) (unit other : Vec dim) (coord next : Vec 4) :
    dist (source first unit coord) (source second other next) ^ 2 =
      ‖coord 2 • unit - next 2 • other‖ ^ 2 + ‖block first coord - block second next‖ ^ 2 := by
  rw [dist_eq_norm, source, source, ← map_sub, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  change _ + ‖frame.symm _ - frame.symm _‖ ^ 2 = _
  rw [← map_sub, frame.symm.norm_map]
  rfl

theorem placed_dist_sq {dim : ℕ} (first second : Rotation) (unit other : Vec dim) (coord next : Vec 4) :
    dist (placed first unit coord) (placed second other next) ^ 2 =
      ‖coord 2 • unit - next 2 • other‖ ^ 2 + (‖block first coord - block second next‖ ^ 2 +
        (coord 3 - next 3) ^ 2) := by
  rw [dist_eq_norm, placed_blocks, placed_blocks, ← map_sub, LinearIsometryEquiv.norm_map,
    WithLp.prod_norm_sq_eq_of_L2]
  change _ + ‖(WithLp.toLp 2 (_, _) - WithLp.toLp 2 (_, _) : WithLp 2 (traceFree × ℝ))‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change _ + (_ + ‖coord 3 - next 3‖ ^ 2) = _
  rw [Real.norm_eq_abs, sq_abs]
  rfl

theorem identity_block_dist (coord next : Vec 4) : ‖block 1 coord - block 1 next‖ ^ 2 =
    (coord 0 - next 0) ^ 2 + (coord 1 - next 1) ^ 2 := by
  simp only [block, conjugate_identity, ← map_sub, frame.norm_map, EuclideanSpace.real_norm_sq_eq]
  norm_num [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

theorem same_axis_dist {dim : ℕ} {unit : Vec dim} (isUnit : ‖unit‖ = 1) (coord next : Vec 4) :
    dist (placed 1 unit coord) (placed 1 unit next) = dist coord next := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [placed_dist_sq, identity_block_dist, ← sub_smul, norm_smul, isUnit, mul_one, Real.norm_eq_abs,
    sq_abs, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  norm_num [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] <;> ring

theorem reference_dist {dim : ℕ} {unit : Vec dim} (isUnit : ‖unit‖ = 1) (pair next : ℝ × ℝ) :
    dist (source 1 unit (reference pair)) (source 1 unit (reference next)) = dist (reference pair) (reference next) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [source_dist_sq, identity_block_dist, ← sub_smul, norm_smul, isUnit, mul_one, Real.norm_eq_abs,
    sq_abs, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  norm_num [Fin.sum_univ_succ, reference, Real.norm_eq_abs, sq_abs] <;> ring

def Compared (lower upper sourceValue physicalValue : ℝ) :=
  lower * sourceValue ≤ physicalValue ∧ physicalValue ≤ upper * sourceValue

theorem compared_of_square {lower upper sourceValue physicalValue original realized factor : ℝ}
    (lo : 0 ≤ lower) (hi : 0 ≤ upper) (nonnegSource : 0 ≤ original) (nonnegImage : 0 ≤ realized)
    (pos : 0 < factor) (sourceSq : original ^ 2 = factor * sourceValue ^ 2)
    (imageSq : realized ^ 2 = factor * physicalValue ^ 2) (compare : Compared lower upper original realized) :
    Compared lower upper |sourceValue| |physicalValue| := by
  constructor
  · apply (sq_le_sq₀ (mul_nonneg lo (abs_nonneg _)) (abs_nonneg _)).mp
    rw [mul_pow, sq_abs, sq_abs]
    have inequality := (sq_le_sq₀ (mul_nonneg lo nonnegSource) nonnegImage).mpr compare.1
    rw [mul_pow, sourceSq, imageSq, mul_left_comm] at inequality
    exact le_of_mul_le_mul_left inequality pos
  · apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hi (abs_nonneg _))).mp
    rw [mul_pow, sq_abs, sq_abs]
    have inequality := (sq_le_sq₀ nonnegImage (mul_nonneg hi nonnegSource)).mpr compare.2
    rw [mul_pow, sourceSq, imageSq, mul_left_comm (upper ^ 2)] at inequality
    exact le_of_mul_le_mul_left inequality pos

def swapPair (index : Fin 3) : Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)] index

theorem swap_chord (index : Fin 3) : ∃ rotation : Rotation, ∃ factor : ℝ, 0 < factor ∧
    ∀ coord : Vec 4, ‖block rotation coord - block 1 coord‖ ^ 2 = factor * gap coord.ofLp index ^ 2 := by
  let perm := Equiv.swap (swapPair index).1 (swapPair index).2
  obtain ⟨rotation, permutes⟩ := Polar.exists_rotation_permuting_diagonal perm
  refine ⟨rotation, if index = 0 then 4 else 1, by split <;> norm_num, fun coord => ?_⟩
  rw [block, block, conjugate_identity]
  change ‖rotation.val * (frame _).val * rotation.valᵀ - (frame _).val‖ ^ 2 = _
  rw [Polar.section_frame_diagonal, permutes, Matrix.diagonal_sub, Matrix.frobenius_norm_diagonal,
    EuclideanSpace.real_norm_sq_eq]
  have prodRoots : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have rootTwo := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have rootThree := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have two : √2 ≠ 0 := by positivity
  have three : √3 ≠ 0 := by positivity
  fin_cases index <;>
    norm_num [perm, swapPair, Polar.eigenvalues, gap, Fin.sum_univ_succ, Equiv.swap_apply_def,
      Real.norm_eq_abs, sq_abs, prodRoots] <;>
    field_simp <;> ring_nf <;> norm_num [rootTwo, rootThree, pow_succ] <;> ring_nf <;> norm_num
  all_goals rw [show √3 ^ 3 = 3 * √3 by rw [pow_succ, rootThree],
    show √3 ^ 4 = 9 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, rootThree]; norm_num] <;> ring

structure SectionBounds (center : PhysicalCenter) (lower upper : ℝ) : Prop where
  meridian : ∀ pair ∈ box, ∀ next ∈ box, Compared lower upper (dist (reference pair) (reference next))
    (dist (physicalPoint center pair.1 pair.2) (physicalPoint center next.1 next.2))
  axial : ∀ pair ∈ box, Compared lower upper |Real.cos pair.1| |physicalPoint center pair.1 pair.2 2|
  gaps : ∀ pair ∈ box, ∀ index, Compared lower upper |gap (reference pair).ofLp index|
    |gap (physicalPoint center pair.1 pair.2).ofLp index|

set_option maxHeartbeats 1500000 in
theorem section_bounds {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : SignedTube dim center normal) : ∃ lower upper, 0 < lower ∧ 0 < upper ∧ SectionBounds center lower upper := by
  obtain ⟨parametrize, embedding, _, realizes, _⟩ := tube.parametrization
  obtain ⟨lower, upper, lo, hi, compare⟩ := CompactSphereChordComparison.embedding_chords embedding
  let unit := sectionAxis dim
  have isUnit : ‖unit‖ = 1 := sectionAxis_unit dim
  have samples (pair next : ℝ × ℝ) (hp : pair ∈ box) (hq : next ∈ box) (first second : Rotation)
      (axis other : Vec dim) (ha : ‖axis‖ = 1) (hb : ‖other‖ = 1) : Compared lower upper
      (dist (source first axis (reference pair)) (source second other (reference next)))
      (dist (placed first axis (physicalPoint center pair.1 pair.2)) (placed second other (physicalPoint center next.1 next.2))) := by
    let foot (arg : ℝ × ℝ) (rot : Rotation) (dir : Vec dim) (hd : ‖dir‖ = 1) : Sphere (dim + 4) :=
      ⟨source rot dir (reference arg), mem_sphere_zero_iff_norm.mpr (source_norm _ hd _)⟩
    have realizeAt (arg : ℝ × ℝ) (harg : arg ∈ box) (rot : Rotation) (dir : Vec dim) (hd : ‖dir‖ = 1) :
        (parametrize (foot arg rot dir hd)).val = placed rot dir (physicalPoint center arg.1 arg.2) :=
      realizes _ harg.1 _ harg.2 rot dir hd _ rfl
    have both := compare (foot pair first axis ha) (foot next second other hb)
    change Compared lower upper _ (dist (parametrize (foot pair first axis ha)).val (parametrize (foot next second other hb)).val) at both
    rwa [realizeAt _ hp, realizeAt _ hq] at both
  refine ⟨lower, upper, lo, hi, ?_⟩
  constructor
  · intro pair hp next hq
    simpa only [same_axis_dist isUnit, reference_dist isUnit] using samples pair next hp hq 1 1 unit unit isUnit isUnit
  · intro pair hp
    have both := samples pair pair hp hp 1 1 unit (-unit) isUnit (by simpa using isUnit)
    apply compared_of_square lo.le hi.le dist_nonneg dist_nonneg (factor := 4) (by norm_num) _ _ both
    all_goals first | rw [source_dist_sq] | rw [placed_dist_sq]
    all_goals simp only [smul_neg, sub_neg_eq_add, ← two_smul ℝ, norm_smul, isUnit, mul_one, sub_self,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero, Real.norm_eq_abs]
    all_goals norm_num [reference, mul_pow, sq_abs] <;> ring
  · intro pair hp index
    obtain ⟨rotation, factor, positive, formula⟩ := swap_chord index
    apply compared_of_square lo.le hi.le dist_nonneg dist_nonneg positive _ _ (samples pair pair hp hp rotation 1 unit unit isUnit isUnit)
    · rw [source_dist_sq, sub_self, norm_zero, zero_pow (by norm_num), zero_add, formula]
    · rw [placed_dist_sq, sub_self, norm_zero, zero_pow (by norm_num), zero_add, sub_self,
        zero_pow (by norm_num), add_zero, formula]

end Cartan.PhysicalChamberOrbitChords

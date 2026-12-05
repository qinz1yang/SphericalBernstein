import Mathlib

noncomputable section

open Manifold MeasureTheory Metric Set
open scoped Manifold Matrix Matrix.Norms.Frobenius InnerProductSpace ContDiff

namespace Cartan

abbrev Vec (dim : ℕ) := EuclideanSpace ℝ (Fin dim)
abbrev Sphere (dim : ℕ) := sphere (0 : Vec (dim + 1)) 1
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def traceFree : Submodule ℝ Mat where
  carrier := {matrix | matrix.IsSymm ∧ matrix.trace = 0}
  zero_mem' := ⟨Matrix.isSymm_zero, Matrix.trace_zero _ _⟩
  add_mem' := fun hm hn => ⟨hm.1.add hn.1, by simp [Matrix.trace_add, hm.2, hn.2]⟩
  smul_mem' := fun scalar _ hm => ⟨hm.1.smul scalar, by simp [Matrix.trace_smul, hm.2]⟩

def frameMatrix (coord : Vec 5) : Mat :=
  let diag := coord 0 * √2 / 2
  let axial := coord 1 * √6 / 6
  let off := fun index : Fin 5 => coord index * √2 / 2
  !![axial + diag, off 2, off 3; off 2, axial - diag, off 4; off 3, off 4, -2 * axial]

def frameCoords (matrix : Mat) : Vec 5 :=
  !₂[(matrix 0 0 - matrix 1 1) * √2 / 2,
    (matrix 0 0 + matrix 1 1 - 2 * matrix 2 2) * √6 / 6,
    matrix 0 1 * √2, matrix 0 2 * √2, matrix 1 2 * √2]

def frame : Vec 5 ≃ₗᵢ[ℝ] traceFree where
  toFun coord := ⟨frameMatrix coord, by
    constructor
    · apply Matrix.IsSymm.ext
      intro row col
      fin_cases row <;> fin_cases col <;> rfl
    · simp [frameMatrix, Matrix.trace, Fin.sum_univ_succ]
      ring⟩
  invFun matrix := frameCoords matrix.val
  left_inv coord := by
    ext index
    fin_cases index <;> norm_num [frameCoords, frameMatrix] <;> ring_nf <;> norm_num <;> ring
  right_inv matrix := by
    obtain ⟨matrix, hsym, htrace⟩ := matrix
    change matrix.IsSymm at hsym
    change matrix.trace = 0 at htrace
    simp [Matrix.trace, Fin.sum_univ_succ] at htrace
    apply Subtype.ext
    ext row col
    fin_cases row <;> fin_cases col <;> norm_num [frameMatrix, frameCoords] <;>
      ring_nf <;> norm_num <;> linarith [hsym.apply 0 1, hsym.apply 0 2, hsym.apply 1 2]
  map_add' first second := by
    apply Subtype.ext
    ext row col
    fin_cases row <;> fin_cases col <;> simp [frameMatrix] <;> ring
  map_smul' scalar coord := by
    apply Subtype.ext
    ext row col
    fin_cases row <;> fin_cases col <;> simp [frameMatrix] <;> ring
  norm_map' coord := by
    change ‖frameMatrix coord‖ = ‖coord‖
    rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    congr 1
    norm_num [frameMatrix, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    ring_nf
    norm_num
    ring

def split (first second : ℕ) : Vec (first + second) ≃ₗᵢ[ℝ] WithLp 2 (Vec first × Vec second) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ => ℝ)

def lastCoord : Vec 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' coord := by
    change ‖coord (default : Fin 1)‖ = ‖coord‖
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

abbrev Blocks (dim : ℕ) := WithLp 2 (Vec dim × WithLp 2 (traceFree × ℝ))

def coordinates (dim : ℕ) : Vec (dim + 6) ≃ₗᵢ[ℝ] Blocks dim :=
  (split dim 6).trans (.withLpProdCongr 2 (.refl ℝ (Vec dim)) <|
    (split 5 1).trans (.withLpProdCongr 2 frame lastCoord))

def conjugate (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (matrix : traceFree) : traceFree :=
  ⟨rotation.val * matrix.val * rotation.valᵀ, by
    constructor
    · change (rotation.val * matrix.val * rotation.valᵀ)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        matrix.property.1.eq, Matrix.mul_assoc]
    · rw [Matrix.trace_mul_cycle,
        (Matrix.mem_orthogonalGroup_iff' _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp
          rotation.property).1, Matrix.one_mul]
      exact matrix.property.2⟩

def act {dim : ℕ} (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) (point : Vec (dim + 6)) : Vec (dim + 6) :=
  let blocks := coordinates dim point
  (coordinates dim).symm <| WithLp.toLp 2
    (WithLp.toLp 2 (orthogonal.val.mulVec (WithLp.ofLp blocks.fst)),
     WithLp.toLp 2 (conjugate rotation blocks.snd.fst, blocks.snd.snd))

def invariant {dim : ℕ} (surface : Set (Sphere (dim + 5))) : Prop :=
  ∀ rotation orthogonal, act rotation orthogonal '' (Subtype.val '' surface) = Subtype.val '' surface

def reflection (dim : ℕ) : Vec (dim + 6) ≃ₗᵢ[ℝ] Vec (dim + 6) :=
  ((split dim 6).trans (.withLpProdCongr 2 (.refl ℝ (Vec dim)) (.neg ℝ))).trans (split dim 6).symm

def sigma {dim : ℕ} (point : Sphere (dim + 5)) : Sphere (dim + 5) :=
  ⟨reflection dim point.val, mem_sphere_zero_iff_norm.mpr <| (LinearIsometryEquiv.norm_map _ _).trans
    (mem_sphere_zero_iff_norm.mp point.property)⟩

def exchangesSides {dim : ℕ} (surface : Set (Sphere (dim + 5))) : Prop :=
  ∃ plus minus : Set (Sphere (dim + 5)),
    IsOpen plus ∧ IsOpen minus ∧ IsConnected plus ∧ IsConnected minus ∧
    Disjoint plus minus ∧ plus ∪ minus = surfaceᶜ ∧ frontier plus = surface ∧
    frontier minus = surface ∧ sigma '' plus = minus ∧ sigma '' minus = plus

def greatSphere {dim : ℕ} (surface : Set (Sphere (dim + 5))) : Prop :=
  ∃ normal : Vec (dim + 6), normal ≠ 0 ∧ surface = {point | ⟪normal, point.val⟫_ℝ = 0}

def area {dim : ℕ} (surface : Set (Sphere (dim + 5))) : ENNReal :=
  μH[(dim : ℝ) + 4] surface

def stationary {dim : ℕ} (surface : Set (Sphere (dim + 5))) : Prop :=
  0 < area surface ∧ area surface < ⊤ ∧
  ∀ flow : ℝ → Diffeomorph (𝓡 (dim + 5)) (𝓡 (dim + 5)) (Sphere (dim + 5)) (Sphere (dim + 5)) ∞,
    (∀ point, flow 0 point = point) →
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 (dim + 5))) (𝓡 (dim + 5)) ∞
      (fun pair : ℝ × Sphere (dim + 5) => flow pair.1 pair.2) →
    (∀ time, area ((flow time) '' surface) < ⊤) ∧
      HasDerivAt (fun time => (area ((flow time) '' surface)).toReal) 0 0

def hypersphereExists (dim : ℕ) : Prop :=
  ∃ embedding : Sphere (dim + 4) → Sphere (dim + 5),
    IsSmoothEmbedding (𝓡 (dim + 4)) (𝓡 (dim + 5)) ∞ embedding ∧
      stationary (range embedding) ∧ invariant (range embedding) ∧
      exchangesSides (range embedding) ∧ ¬ greatSphere (range embedding)

structure FoldedBase where
  height : List ℚ
  turn : Fin 16 → List ℚ

structure Seed where
  rows : Fin 12 → List ℚ

structure Profile where
  sites : Fin 31 → ℚ
  ordinates : Fin 31 → Fin 96 → Fin 525 → ℚ

def firstScale : ℝ := 8070450532247929 / 2 ^ 58
def secondScale : ℝ := 7747632510958012 / 2 ^ 61
def splineScale : ℝ := 6646139978924579364519035301401723 / 2 ^ 117

def stretch (scale radial : ℝ) := scale + (1 - scale) * radial
def native (scale radial : ℝ) := radial / stretch scale radial

def cheb (order : ℕ) (value : ℝ) := (Polynomial.Chebyshev.T ℝ (order : ℤ)).eval value

def radialRowAt (scale : ℝ) (coeff : List ℚ) (radial : ℝ) :=
  ∑ index : Fin coeff.length, (coeff[index] : ℝ) * cheb index (2 * native scale radial - 1)

def turnField (first second : ℝ) (base : FoldedBase) (radial angularSq : ℝ) :=
  ∑ band : Fin 16, native second radial ^ (3 * band.val + 3) *
    radialRowAt first (base.turn band) radial * cheb band (2 * angularSq - 1)

def seedAngle (first second : ℝ) (seed : Seed) (radial sine : ℝ) :=
  (Real.sqrt (native second radial)) ^ 3 * ∑ band : Fin 12,
    native second radial ^ (3 * band.val) * radialRowAt first (seed.rows band) radial *
    cheb (2 * band.val + 1) sine

def clampedKnot (spans index : ℕ) : ℝ :=
  (1 - Real.cos ((min spans (index - 13) : ℕ) * Real.pi / spans)) / 2

def splinePiece (spans : ℕ) : ℕ → ℕ → ℝ → ℝ
  | 0, index, value => if clampedKnot spans index ≤ value ∧ value < clampedKnot spans (index + 1) then 1 else 0
  | degree + 1, index, value =>
    (value - clampedKnot spans index) / (clampedKnot spans (index + degree + 1) - clampedKnot spans index) *
      splinePiece spans degree index value +
    (clampedKnot spans (index + degree + 2) - value) /
      (clampedKnot spans (index + degree + 2) - clampedKnot spans (index + 1)) *
      splinePiece spans degree (index + 1) value

def basisSpline {spans : ℕ} (index : Fin (spans + 13)) (value : ℝ) : ℝ :=
  if value = 1 then (if index.val = spans + 12 then 1 else 0) else splinePiece spans 13 index.val value

def fitControl (profile : Profile) (band : Fin 96) (index : Fin 525) (param : ℂ) : ℂ :=
  if index.val < min (3 * band.val) 14 then 0 else
    ∑ site : Fin 31, (profile.ordinates site band index : ℂ) *
      ∏ other ∈ Finset.univ.erase site,
        (param - (profile.sites other : ℂ)) / ((profile.sites site : ℂ) - (profile.sites other : ℂ))

def legendre (order : ℕ) (sine : ℝ) : ℝ :=
  (Polynomial.shiftedLegendre order).eval₂ (Int.castRingHom ℝ) ((1 - sine) / 2)

def normalAngle (seed : Seed) (profile : Profile) (param : ℂ) (radial sine : ℝ) : ℂ :=
  let value := native splineScale radial
  (seedAngle firstScale secondScale seed radial sine : ℂ) + ((Real.sqrt value) ^ 3 : ℝ) *
    ∑ band : Fin 96, (legendre (2 * band.val + 1) sine : ℂ) *
      ∑ index : Fin 525, (basisSpline (spans := 512) index value : ℂ) * fitControl profile band index param

def rotateSection (angle : ℝ) (sectionVec : Vec 4) : Vec 4 :=
  !₂[Real.cos angle * sectionVec 0 - Real.sin angle * sectionVec 1,
    Real.sin angle * sectionVec 0 + Real.cos angle * sectionVec 1, sectionVec 2, sectionVec 3]

def foldedFrame (first second : ℝ) (base : FoldedBase) (beta label : ℝ) : Vec 4 × Vec 4 :=
  let radius := Real.sin beta
  let axial := Real.cos beta
  let radial := radius ^ 2
  let sine := Real.sin (3 * label)
  let cosn := Real.cos (3 * label)
  let angularSq := sine ^ 2
  let prodSq := angularSq * (1 - angularSq)
  let height := radialRowAt first base.height radial
  let turn := turnField first second base radial angularSq
  let angle := label + Real.arctan (sine * cosn * turn)
  let factor := (1 + prodSq * turn ^ 2)⁻¹
  let tangent := 1 + factor * (3 * (1 - 2 * angularSq) * turn + 6 * prodSq *
    deriv (turnField first second base radial) angularSq)
  let slope := -(3 * height + 2 * radial * deriv (radialRowAt first base.height) radial) * tangent +
    6 * radial * (1 - angularSq) * deriv (fun arg => turnField first second base arg angularSq) radial *
      height * factor
  let meridian := -radial * height * tangent + (1 - radial) * slope
  let axialNormal := -height * tangent - slope
  let ray : Vec 4 := !₂[radius, 0, axial, radius ^ 3 * sine * height]
  let normal : Vec 4 := !₂[radial * sine * meridian, -3 * radial * cosn * height,
    axial * radius ^ 3 * sine * axialNormal, tangent]
  (rotateSection angle (‖ray‖⁻¹ • ray), rotateSection angle (‖normal‖⁻¹ • normal))

def rawRay (base : FoldedBase) (seed : Seed) (profile : Profile) (param : ℂ)
    (beta label : ℝ) (slot : Fin 4) : ℂ :=
  let framePair := foldedFrame firstScale secondScale base beta label
  let angle := normalAngle seed profile param ((Real.sin beta) ^ 2) (Real.sin (3 * label))
  (framePair.1 slot : ℂ) * Complex.cos angle + (framePair.2 slot : ℂ) * Complex.sin angle

def baseFactors (first second : ℝ) (base : FoldedBase) (radial angularSq : ℝ) : ℝ × ℝ × ℝ :=
  let height := radialRowAt first base.height radial
  let turn := turnField first second base radial angularSq
  let prodSq := angularSq * (1-angularSq)
  let factor := (1 + prodSq * turn ^ 2)⁻¹
  let tangent := 1 + factor * (3 * (1-2*angularSq) * turn +
    6 * prodSq * deriv (turnField first second base radial) angularSq)
  let slope := -(3 * height + 2 * radial * deriv (radialRowAt first base.height) radial) * tangent +
    6 * radial * (1-angularSq) * deriv (fun arg => turnField first second base arg angularSq) radial * height * factor
  let raySq := 1 + radial ^ 3 * angularSq * height ^ 2
  (raySq, raySq * tangent ^ 2 + radial ^ 2 * ((1-radial) * angularSq * slope ^ 2 +
    9 * (1-angularSq) * height ^ 2), -height * tangent - slope)

structure MovingData where
  base : FoldedBase
  seed : Seed
  profile : Profile

abbrev Field (target : Type*) := ℝ → ℝ → target

def derivAxis {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    (axis : Fin 2) (field : Field target) (first second : ℝ) : target :=
  if axis = 0 then deriv (fun arg => field arg second) first else deriv (field first) second

def gap {scalar : Type*} [_root_.Field scalar] [Algebra ℝ scalar] (point : Fin 4 → scalar) : Fin 3 → scalar :=
  ![point 0, point 0 + algebraMap ℝ scalar (Real.sqrt 3) * point 1,
    point 0 - algebraMap ℝ scalar (Real.sqrt 3) * point 1]

def exteriorNormal {scalar : Type*} [CommRing scalar] (cols : Fin 3 → Fin 4 → scalar)
    (slot : Fin 4) : scalar :=
  (-1) ^ (slot.val + 3) * (Matrix.of fun row col : Fin 3 => cols row (slot.succAbove col)).det

def rawColumns (ray : Field (Fin 4 → ℂ)) (beta label : ℝ) : Fin 3 → Fin 4 → ℂ :=
  ![ray beta label, derivAxis 0 ray beta label, fun slot => derivAxis 1 ray beta label slot / Real.sin beta]

def weightedCofactor (cols : Fin 3 → Fin 4 → ℂ) (param : ℂ) (first second : Fin 2) : ℂ :=
  let minor := fun (axis : Fin 2) (row col : Fin 4) =>
    cols (axis.succ.succAbove 0) row * cols (axis.succ.succAbove 1) col -
    cols (axis.succ.succAbove 0) col * cols (axis.succ.succAbove 1) row
  (-1 : ℂ) ^ (first.val + second.val) * ∑ row : Fin 4, ∑ col : Fin 4,
    if row < col then (if row = 2 ∨ col = 2 then 1 else param) *
      minor first row col * minor second row col else 0

structure Cofactors where
  numerator : ℂ
  divider : ℝ
  multiplier : ℝ
  axialFactor : ℝ
  gapFactor : ℝ
  weightedSq : ℝ
  horizontalSq : ℝ

def cofactorFields (data : MovingData) (param : ℂ) (radial angularSq : ℝ) : Cofactors :=
  let beta := Real.arcsin (√radial)
  let label := Real.arcsin (√angularSq) / 3
  let radius := Real.sin beta
  let axial := Real.cos beta
  let trig := Real.cos (3 * label)
  let oddFactor := radius * Real.sin (3 * label)
  let ray := rawRay data.base data.seed data.profile param
  let point := ray beta label
  let cols := rawColumns ray beta label
  let normal := exteriorNormal cols
  let weighted := ∑ slot : Fin 4, (if slot = 2 then param else 1) * normal slot ^ 2
  let jacSq := ∑ slot : Fin 4, normal slot ^ 2
  let strip := (radius ^ 3 * trig : ℝ)
  let cubic := (∏ index : Fin 3, gap point index) / strip
  let orbit := (∑ index : Fin 3, gap normal index * ∏ other ∈ Finset.univ.erase index,
    gap point other) / strip
  let axialFactor := point 2 / axial
  let contraction := ∑ first : Fin 2, ∑ second : Fin 2,
    weightedCofactor cols param first second *
    (∑ slot : Fin 4, normal slot * derivAxis first (derivAxis second ray) beta label slot) /
    (if first = 0 then 1 else (radius : ℂ)) / (if second = 0 then 1 else (radius : ℂ))
  let numerator := (axialFactor * (cubic * contraction - weighted * orbit) -
    3 * cubic * weighted * normal 2 / axial) / oddFactor
  let horiz := ((point 0).re ^ 2 + (point 1).re ^ 2 + (point 3).re ^ 2) /
    (radial * axialFactor.re ^ 2)
  let strippedGap := cubic.re / axialFactor.re ^ 3
  ⟨numerator, axialFactor.re * √jacSq.re * weighted.re * cubic.re,
    √horiz / (√strippedGap * weighted.re ^ (5 / 4 : ℝ)),
    axialFactor.re, strippedGap, weighted.re, horiz⟩

def strippedTrace (data : MovingData) (param : ℝ) : Field ℝ := fun radial angularSq =>
  let cf := cofactorFields data param radial angularSq
  cf.numerator.re / cf.divider

def traceGrad {scalar : Type*} [RCLike scalar] (field : Field scalar) (radial angularSq : ℝ) :
    EuclideanSpace scalar (Fin 2) :=
  let value := field radial angularSq
  !₂[(√((1 - radial) * angularSq) : ℝ) • (value + (2 * radial) • derivAxis 0 field radial angularSq),
    (3 * √(1 - angularSq) : ℝ) • (value + (2 * angularSq) • derivAxis 1 field radial angularSq)]

def unitSquare (radial angularSq : ℝ) := radial ∈ Ioo (0 : ℝ) 1 ∧ angularSq ∈ Ioo (0 : ℝ) 1

def squareIntegral (field : Field ℝ) := ∫ radial in (0 : ℝ)..1, ∫ angularSq in (0 : ℝ)..1,
  field radial angularSq

def positiveIntegral (right top : ℝ) (field : Field ℝ) : ENNReal :=
  ∫⁻ first in Ioo 0 right, ∫⁻ second in Ioo 0 top, ENNReal.ofReal (field first second)

def etaDensity (radial angularSq : ℝ) := 2 * radial ^ 3 * √(radial * angularSq) * (1 - radial)

def forcingEnergy (data : MovingData) (param : ℝ) := positiveIntegral 1 1 fun radial angularSq =>
  let cf := cofactorFields data param radial angularSq
  etaDensity radial angularSq * (cf.multiplier * cf.numerator.re) ^ 2

def nodalBounds (data : MovingData) (param : ℝ) (units : Fin 4 → ℕ) : Prop :=
  let upper := fun index => ((units index : ℝ) / 2 ^ 240) ^ 2
  forcingEnergy data param ≤ ENNReal.ofReal (upper 0) ∧
  ∀ radial angularSq, unitSquare radial angularSq →
    let value := strippedTrace data param radial angularSq
    radial * angularSq * value ^ 2 ≤ upper 1 ∧ value ^ 2 ≤ upper 2 ∧
    ‖traceGrad (strippedTrace data param) radial angularSq‖ ^ 2 ≤ upper 3

def quarterNodes (data : MovingData) := ∀ index : Fin 129,
  nodalBounds data ((1 - Real.cos (index.val * Real.pi / 128)) / 8)
    ![3273058186385511636365586655323972146652217628937964763,
      195000367206876702273885970324699744665792551562282086460397,
      222104621517758639394316740519254792813046003163731386790355702,
      8684954961605410756759577982118817366133390192485394968055385304938]

def physicalNodes (data : MovingData) := ∀ index : Fin 4,
  nodalBounds data (3 / (7 + 2 * (index.val : ℝ)))
    ![1283057114821060821443050134726481718433980337585376295,
      74143844455609780842539459558340119691847141978678313241475,
      100729599384953562861573055268045291488829874100808380880733016,
      3302229419737044659327685307400977333525035952000956968193812392716]

def ellipse (cap radius : ℝ) : Set ℂ := {param | ∃ root : ℂ, ‖root‖ = radius ∧
  param = (cap : ℂ) / 2 * (1 + (root + root⁻¹) / 2)}

def positiveChart (data : MovingData) (param : ℝ) (radial angularSq : ℝ) :=
  let cf := cofactorFields data param radial angularSq
  0 < cf.axialFactor ∧ 0 < cf.gapFactor ∧ 0 < cf.weightedSq ∧ 0 < cf.horizontalSq ∧
    0 < cf.horizontalSq + radial * (1 - radial) *
      deriv (fun arg => (cofactorFields data param arg angularSq).horizontalSq) radial

def integralEnvelope (data : MovingData) : Prop :=
  ∀ target ∈ Icc (0 : ℝ) (1/4),
    (∀ sample ∈ Icc (0 : ℝ) (1/4), ∀ radial angularSq, unitSquare radial angularSq →
      let cf := cofactorFields data target radial angularSq
      positiveChart data target radial angularSq ∧ 0 < cf.multiplier ∧
      cf.multiplier ≤ 12 * (cofactorFields data sample radial angularSq).multiplier) ∧
    ∀ param ∈ ellipse (1/4) 8, positiveIntegral 1 1 (fun radial angularSq =>
      etaDensity radial angularSq * ((cofactorFields data target radial angularSq).multiplier *
        ‖(cofactorFields data param radial angularSq).numerator‖) ^ 2) < ENNReal.ofReal (2 ^ 453 / 20)

def derivativeEnvelope (data : MovingData) : Prop :=
  ∀ target ∈ Icc (0 : ℝ) (1/4), ∀ radial angularSq, unitSquare radial angularSq →
    let divider := fun (param : ℝ) rad ang => (cofactorFields data param rad ang).divider
    let frozen := fun (param : ℂ) rad ang =>
      (cofactorFields data param rad ang).numerator / (divider target rad ang : ℂ)
    (∀ sample ∈ Icc (0 : ℝ) (1/4),
      let ratio := fun rad ang => divider sample rad ang / divider target rad ang
      0 < divider target radial angularSq ∧ ratio radial angularSq ≤ 32 ∧
      ‖(!₂[2 * radial * √((1-radial)*angularSq) * derivAxis 0 ratio radial angularSq,
          6 * angularSq * √(1-angularSq) * derivAxis 1 ratio radial angularSq] : Vec 2)‖ ≤ 49152) ∧
    ∀ param ∈ ellipse (1/4) 8,
      √(radial * angularSq) * ‖frozen param radial angularSq‖ ≤ 2 ^ 49 ∧
      ‖traceGrad (frozen param) radial angularSq‖ ≤ 2 ^ 65

def compactPoint (data : MovingData) (param : ℝ) (beta label : ℝ) : Vec 4 :=
  WithLp.toLp 2 fun slot => (rawRay data.base data.seed data.profile param beta label slot).re

def axialScale (data : MovingData) (param radial label : ℝ) : ℝ :=
  let sine := Real.sin (3 * label)
  let factors := baseFactors firstScale secondScale data.base radial (sine ^ 2)
  let angle := (normalAngle data.seed data.profile param radial sine).re
  Real.cos angle / √factors.1 + Real.sin angle * (√radial) ^ 3 * sine * factors.2.2 / √factors.2.1

def targetSq (data : MovingData) (param radial label : ℝ) : ℝ :=
  (1-radial) * axialScale data param radial label ^ 2

def sourceBeta (data : MovingData) (param logq label : ℝ) : ℝ :=
  let square := Real.exp (2 * logq)
  Real.arcsin (√(sInf {radial ∈ Icc (0 : ℝ) 1 | targetSq data param radial label = square / (1 + square)}))

def direction {size : ℕ} (point : Vec size) := ‖point‖⁻¹ • point

def angularSlice (data : MovingData) (param : ℝ) : Field (Vec 3) := fun logq label =>
  let point := compactPoint data param (sourceBeta data param logq label) label
  direction !₂[point 0, point 1, point 3]

def crossVec (first second : Vec 3) : Vec 3 := WithLp.toLp 2 (crossProduct first.ofLp second.ofLp)

def timeRate (param logq : ℝ) := √(1 + param / Real.exp (2 * logq))

def sliceNormal (points : Field (Vec 3)) (logq label : ℝ) :=
  direction (crossVec (points logq label) (derivAxis 1 points logq label))

def sliceGap (point : Vec 3) := gap ![point 0, point 1, (0 : ℝ), point 2]

structure Slice where
  point : Vec 3
  normal : Vec 3
  length : ℝ
  drift : ℝ
  speed : ℝ
  curv : Fin 4 → ℝ
  jac : ℝ

def measureSlice (points : Field (Vec 3)) (param logq label : ℝ) : Slice :=
  let point := points logq label
  let normal := sliceNormal points logq label
  let tangent := derivAxis 1 points logq label
  let velocity := timeRate param logq • derivAxis 0 points logq label
  let length := ‖tangent‖
  let curv := Fin.cons (⟪derivAxis 1 (derivAxis 1 points) logq label, normal⟫_ℝ / length ^ 2)
    (fun index => -sliceGap normal index / sliceGap point index)
  ⟨point, normal, length, ⟪velocity,tangent⟫_ℝ / length ^ 2, ⟪velocity,normal⟫_ℝ, curv,
    length * (∏ index : Fin 3, sliceGap point index) / Real.cos (3 * label)⟩

def parallelSlice (points : Field (Vec 3)) (logq label height : ℝ) :=
  Real.cos height • points logq label + Real.sin height • sliceNormal points logq label

abbrev Coords (size : ℕ) := Fin size → ℝ
abbrev SqMat (size : ℕ) := Matrix (Fin size) (Fin size) ℝ

def coordinateDeriv {size : ℕ} {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    (field : Coords size → target) (point : Coords size) (axis : Fin size) :=
  deriv (fun arg => field (Function.update point axis arg)) (point axis)

def tubeChart (points : Field (Vec 3)) (coord : Coords 6) : Vec 6 :=
  let pos := parallelSlice points (coord 0) (coord 1) (coord 2)
  let skew : Mat := !![0,-coord 3,coord 4;coord 3,0,-coord 5;-coord 4,coord 5,0]
  let rotation := (1 + skew) * (1 - skew)⁻¹
  let matrix := frameMatrix !₂[pos 0,pos 1,0,0,0]
  let coeff := frameCoords (rotation * matrix * rotationᵀ)
  WithLp.toLp 2 (Fin.snoc coeff.ofLp (pos 2))

def tubeMetric (points : Field (Vec 3)) (param : ℝ) (coord : Coords 6) : SqMat 6 :=
  let vel := coordinateDeriv (tubeChart points) coord
  Matrix.of fun first second => ⟪vel first, vel second⟫_ℝ +
    if first = 0 ∧ second = 0 then (timeRate param (coord 0))⁻¹ ^ 2 else 0

def christoffel {size : ℕ} (metric : Coords size → SqMat size) (coord : Coords size)
    (upper first second : Fin size) := (∑ lower : Fin size, (metric coord)⁻¹ upper lower *
      (coordinateDeriv metric coord first lower second + coordinateDeriv metric coord second lower first -
       coordinateDeriv metric coord lower first second)) / 2

def quadratic {size : ℕ} (matrix : SqMat size) (vec : Coords size) : ℝ := vec ⬝ᵥ matrix.mulVec vec

def tubeLevel (points : Field (Vec 3)) (param : ℝ) (coord : Coords 6) :=
  let sl := measureSlice points param (coord 0) (coord 1)
  let speedZ := deriv (fun label => (measureSlice points param (coord 0) label).speed) (coord 1) / sl.length
  let height := coord 2
  (if height = 0 then 1 else Real.tan height / height) *
    ((∑ index : Fin 4, (1 + sl.curv index ^ 2) / (1 - sl.curv index * Real.tan height)) +
      speedZ ^ 2 / ((1 + sl.speed ^ 2) * (1 - sl.curv 0 * Real.tan height)))

def tensorBounds (points : Field (Vec 3)) (param : ℝ) (coord : Coords 6) : Prop :=
  let metric := tubeMetric points param
  let inverse := (metric coord)⁻¹
  let conn := christoffel metric
  let hess := fun pos => Matrix.of fun first second => -conn pos 2 first second
  let third := fun axis first second => coordinateDeriv hess coord axis first second -
    ∑ index : Fin 6, (conn coord index axis first * hess coord index second +
      conn coord index axis second * hess coord first index)
  let level := tubeLevel points param
  1 ≤ inverse 2 2 ∧ inverse 2 2 < 2 ^ 2 ∧
    (∀ vec, |quadratic (hess coord) vec| ≤ 12 * quadratic (metric coord) vec) ∧
    (∑ axis, ∑ first, ∑ second, ∑ axis', ∑ first', ∑ second',
      inverse axis axis' * inverse first first' * inverse second second' *
        third axis first second * third axis' first' second') < 1536 ^ 2 ∧
    |level coord| < 96 ∧ quadratic inverse (coordinateDeriv level coord) < 24000 ^ 2

def compactNormal (points : Field (Vec 4)) (beta label : ℝ) : Vec 4 :=
  direction <| WithLp.toLp 2 <| exteriorNormal ![(points beta label).ofLp,
    (derivAxis 0 points beta label).ofLp, (derivAxis 1 points beta label).ofLp]

def conversion (data : MovingData) (param : ℝ) (prescribed : Bool) (coord : Coords 6) :=
  let points := angularSlice data param
  let sl := measureSlice points param (coord 0) (coord 1)
  let beta := sourceBeta data param (coord 0) (coord 1)
  let compact := compactPoint data param
  let axial := compact beta (coord 1) 2
  let normal := compactNormal compact beta (coord 1)
  let value := √(1 - axial ^ 2) / √(1 - (1 - param) * normal 2 ^ 2)
  if prescribed then value / ∏ index : Fin 4, (Real.cos (coord 2) - sl.curv index * Real.sin (coord 2))
  else √(1 + sl.speed ^ 2) * value

def conversionCeilings (param : ℝ) : Fin 11 → ℝ :=
  ![2,16,8,2,16,8,25,if param = 3/7 then 161/256 else 164/256,4,10,64]

def speedConversion (data : MovingData) (param : ℝ) (coord : Coords 6) :=
  let points := angularSlice data param
  let sl := measureSlice points param (coord 0) (coord 1)
  let metric := tubeMetric points param coord
  let beta := fun pos : Coords 6 => sourceBeta data param (pos 0) (pos 1)
  let ceiling := conversionCeilings param
  let shapeSq := ∑ index, sl.curv index ^ 2
  let slopeSq := (deriv (fun label => (measureSlice points param (coord 0) label).speed) (coord 1) / sl.length) ^ 2
  shapeSq < ceiling 6 ∧ sl.speed ^ 2 ≤ ceiling 7 ∧ slopeSq < ceiling 8 ∧
    sl.length ^ 2 < ceiling 10 ∧ sl.length ^ 2 ≤ ceiling 9 * sl.jac * √(1 + sl.speed ^ 2) ∧
    ∀ prescribed : Bool, let mult := conversion data param prescribed
      0 < mult coord ∧ mult coord ≤ ceiling (if prescribed then 3 else 0) ∧
      quadratic metric⁻¹ (coordinateDeriv mult coord) ≤ ceiling (if prescribed then 4 else 1) ^ 2 ∧
      ∀ vec, mult coord ^ 2 * ((coordinateDeriv beta coord ⬝ᵥ vec) ^ 2 +
        (Real.sin (beta coord) * vec 1) ^ 2) ≤ ceiling (if prescribed then 5 else 2) ^ 2 * quadratic metric vec

def sheetBounds (points : Field (Vec 3)) (param logq label height : ℝ) :=
  let sl := measureSlice points param logq label
  let tangent := derivAxis 1 points logq label
  let radSq := (sl.point 0) ^ 2 + (sl.point 1) ^ 2
  0 < sl.length ∧ 0 < sl.jac ∧ (∀ index, 0 < sliceGap sl.point index) ∧
    1/16 < radSq ∧ 1/2 < ((sl.point 0 * tangent 1 - sl.point 1 * tangent 0) / radSq + 2 * tangent 2) ∧
    ∀ index, 0 < Real.cos height - sl.curv index * Real.sin height

def geoParams (param : ℝ) := param ∈ Icc (0 : ℝ) (1/3) ∨ param = 3/7

def closedChart (data : MovingData) : Prop :=
  ∀ param, geoParams param → ∀ label ∈ Icc (0 : ℝ) (Real.pi/6), ∀ radial ∈ Icc (0 : ℝ) 1,
    0 < (baseFactors firstScale secondScale data.base radial (Real.sin (3 * label) ^ 2)).2.1 ∧
    0 < axialScale data param radial label ∧
    derivWithin (fun arg => targetSq data param arg label) (Icc 0 1) radial < 0

def cylinderGeometry (data : MovingData) :=
  ∀ param, geoParams param → ∀ logq label height : ℝ, label ∈ Ioo (0 : ℝ) (Real.pi/6) →
    |height| ≤ 1 / 2 ^ 15 → let points := angularSlice data param
    let coord : Coords 6 := ![logq,label,height,0,0,0]
    sheetBounds points param logq label height ∧ tensorBounds points param coord ∧
      speedConversion data param coord

def timeWeight (param logq : ℝ) :=
  let invSq := Real.exp (-2 * logq)
  Real.exp (-5 * logq) * if param = 0 then Real.exp (-3 * invSq / 2)
    else (1 + param * invSq) ^ (-(5 + 3 / param) / 2)

def contactDensity (points : Field (Vec 3)) (param logq label height slopeX slopeZ : ℝ) :=
  let surface := fun xx zz => parallelSlice points xx zz height
  let heightVel := deriv (parallelSlice points logq label) height
  let timeVel := timeRate param logq • (derivAxis 0 surface logq label + slopeX • heightVel)
  let tangent := derivAxis 1 surface logq label + slopeZ • heightVel
  let density := √((1 + ‖timeVel‖ ^ 2) * ‖tangent‖ ^ 2 - ⟪timeVel, tangent⟫_ℝ ^ 2)
  timeWeight param logq / timeRate param logq * density * ∏ index : Fin 3, sliceGap (surface logq label) index

def contactTrace (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) (logq label : ℝ) :=
  let lag := contactDensity points param
  let slopeX := derivAxis 0 height
  let slopeZ := derivAxis 1 height
  let first := fun xx zz => deriv (fun vel => lag xx zz (height xx zz) vel (slopeZ xx zz)) (slopeX xx zz)
  let second := fun xx zz => deriv (lag xx zz (height xx zz) (slopeX xx zz)) (slopeZ xx zz)
  let direct := deriv (fun arg => lag logq label arg (slopeX logq label) (slopeZ logq label)) (height logq label)
  let sl := measureSlice points param logq label
  (derivAxis 0 first logq label + derivAxis 1 second logq label - direct) /
    (timeWeight param logq / timeRate param logq * Real.cos (3 * label) * sl.jac)

def endBarriers (data : MovingData) := ∀ param : ℝ,
  (param ∈ Icc (0 : ℝ) (1/4) ∨ param ∈ ({3/7,1/3,3/11} : Set ℝ)) →
  ∀ logq label amp : ℝ, label ∈ Ioo (0 : ℝ) (Real.pi/6) → |amp| ≤ 1 / 2 ^ 20 →
    let margin := fun (shape : Field ℝ) => -deriv (fun scale =>
      contactTrace (angularSlice data param) param (fun xx zz => scale * shape xx zz) logq label) amp
    (Real.exp logq ≤ 3/8 → 1 < margin (fun xx _ => 1 - 4 * Real.exp (2 * xx))) ∧
    (11 ≤ Real.exp logq → 1 < margin (fun _ zz => 1 + 5 * Real.sin (3 * zz) - Real.sin (3 * zz) ^ 2))

structure PhysicalCenter where
  base : FoldedBase
  seed : Seed
  baseStretch : ℚ
  turnStretch : ℚ
  knotStretch : ℚ
  angleStretch : ℚ
  constantRows : Fin 3 → ℚ
  controls : Fin 266 → Fin 205 → ℚ
  changeTable : Fin 256 → Fin 64 → Fin 8 → ℤ × ℤ

def physicalControl (center : PhysicalCenter) (row : Fin 269) (col : Fin 205) : ℚ :=
  if small : row.val < 3 then center.constantRows ⟨row.val, small⟩
  else center.controls ⟨row.val - 3, by omega⟩ col

def physicalAngle (center : PhysicalCenter) (beta label : ℝ) :=
  let radial := Real.sin beta ^ 2
  let sine := Real.sin (3 * label)
  let nativeRad := native center.knotStretch radial
  let rowVal := fun (row : Fin 269) => ∑ col : Fin 205,
    (physicalControl center row col : ℝ) * basisSpline (spans := 192) col (sine ^ 2)
  let tensor := ∑ row : Fin 269, basisSpline (spans := 256) row nativeRad * rowVal row
  let lead := ∑ row : Fin 269, basisSpline (spans := 256) row nativeRad * (physicalControl center row 0 : ℝ)
  let knot := clampedKnot 256 14
  let transition := (nativeRad - knot / 256) / (knot / 64 - knot / 256)
  let cut := if transition ≤ 0 then 0 else if 1 ≤ transition then 1 else
    Real.exp (-1 / transition) / (Real.exp (-1 / transition) + Real.exp (-1 / (1 - transition)))
  seedAngle center.baseStretch center.turnStretch center.seed radial sine +
    (Real.sin beta / √(stretch center.angleStretch radial)) ^ 3 * sine * (lead + cut * (tensor - lead))

def physicalFrame (center : PhysicalCenter) := foldedFrame center.baseStretch center.turnStretch center.base

def physicalPoint (center : PhysicalCenter) (beta label : ℝ) :=
  let base := physicalFrame center beta label
  let angle := physicalAngle center beta label
  Real.cos angle • base.1 + Real.sin angle • base.2

structure PhysicalGeometry where
  metric : SqMat 2
  secondForm : SqMat 2
  gapCurv : Fin 3 → ℝ
  axialCurv : ℝ
  potential : ℝ
  trace : ℝ
  density : ℝ

def physicalGeometry (dim : ℕ) (points : Field (Vec 4)) (beta label : ℝ) : PhysicalGeometry :=
  let point := points beta label
  let normal := compactNormal points beta label
  let vel := fun axis => derivAxis axis points beta label
  let metric := Matrix.of fun first second => ⟪vel first,vel second⟫_ℝ
  let form := Matrix.of fun first second => ⟪derivAxis first (derivAxis second points) beta label,normal⟫_ℝ
  let shape := metric⁻¹ * form
  let gapCurv := fun index => -(gap normal.ofLp index / gap point.ofLp index)
  let axialCurv := -normal 2 / point 2
  let potential := (dim + 4 : ℕ) + (shape * shape).trace + (∑ index, gapCurv index ^ 2) + (dim - 1 : ℕ) * axialCurv ^ 2
  let trace := shape.trace + (∑ index, gapCurv index) + (dim - 1 : ℕ) * axialCurv
  let density := √metric.det * (∏ index : Fin 3, gap point.ofLp index) * point 2 ^ (dim - 1)
  ⟨metric,form,gapCurv,axialCurv,potential,trace,density⟩

def interior (beta label : ℝ) := beta ∈ Ioo (0 : ℝ) (Real.pi/2) ∧ label ∈ Ioo (0 : ℝ) (Real.pi/6)

def baseBounds (dim : ℕ) (center : PhysicalCenter) : Prop :=
  (0 < center.baseStretch ∧ 0 < center.turnStretch ∧ 0 < center.knotStretch ∧ 0 < center.angleStretch) ∧
  3/2 < radialRowAt center.baseStretch center.base.height 1 ∧
  (∀ radial ∈ Icc (0 : ℝ) 1, ∀ angularSq ∈ Icc (0 : ℝ) 1,
    let twist := turnField center.baseStretch center.turnStretch center.base radial angularSq
    0 < radialRowAt center.baseStretch center.base.height radial ∧
    0 < 1-3*angularSq*twist + angularSq*(1-angularSq)*twist^2*(angularSq*twist-3) ∧
    0 < (baseFactors center.baseStretch center.turnStretch center.base radial angularSq).2.1) ∧
  ∀ beta label, interior beta label →
    let radial := Real.sin beta ^ 2
    let points := fun xx zz => (physicalFrame center xx zz).1
    let geometry := physicalGeometry dim points beta label
    let sourceMetric : SqMat 2 := Matrix.diagonal ![1,radial]
    let bound : ℝ := if dim = 4 then 14 else 16
    geometry.metric.PosDef ∧ (bound • geometry.metric - geometry.secondForm).PosDef ∧
      (bound • geometry.metric + geometry.secondForm).PosDef ∧
      ((49 : ℝ) • sourceMetric - geometry.metric).PosDef ∧
      (∑ index, geometry.gapCurv index ^ 2) < 48 ^ 2 ∧ geometry.axialCurv ^ 2 < 48 ^ 2 ∧
      (if dim = 4 then (535 : ℝ)/1024 else 538/1024) ≤ √(1 - (points beta label 3) ^ 2)

def sourceSection (beta label : ℝ) : Vec 3 :=
  !₂[Real.sin beta * Real.cos label, Real.sin beta * Real.sin label, Real.cos beta]

def baseChord (dim : ℕ) (center : PhysicalCenter) : Prop :=
  ∀ beta ∈ Icc (0 : ℝ) (Real.pi/2), ∀ label ∈ Icc (0 : ℝ) (Real.pi/6),
  ∀ beta' ∈ Icc (0 : ℝ) (Real.pi/2), ∀ label' ∈ Icc (-(Real.pi/6)) (Real.pi/6),
    let base := physicalFrame center beta label
    let chord := (physicalFrame center beta' label').1 - base.1
    let accel : ℝ := if dim = 4 then 15 else 17
    2/49 < ‖chord‖ ∨ ‖sourceSection beta label - sourceSection beta' label'‖ < 2 / (7 * accel) ∨
    (∀ xx ∈ uIcc beta beta', ∀ zz ∈ uIcc label label', ‖(physicalFrame center xx zz).1 - base.1‖ < 2 / accel) ∨
    (chord ≠ 0 ∧ 2 * |⟪base.2,chord⟫_ℝ| < 49 * ‖chord‖ ^ 2)

def physicalBounds (dim : ℕ) (center : PhysicalCenter) : Prop :=
  ∀ beta label, interior beta label →
    let points := physicalPoint center
    let geometry := physicalGeometry dim points beta label
    let angle := physicalAngle center beta label
    let base := physicalFrame center beta label
    let ray := Real.cos angle • base.2 - Real.sin angle • base.1
    angle ^ 2 ≤ (if dim = 4 then (78764318769 : ℝ) else 42857846534) / 2 ^ 48 ∧
    (if dim = 4 then (12582921 : ℝ) else 12582930) / 2 ^ 24 ≤ ⟪compactNormal points beta label,ray⟫_ℝ ∧
    geometry.potential < (if dim = 4 then 4393 else 1346) ∧
    |geometry.trace| ≤ (if dim = 4 then 1/2500000000 else 1/10^8)

def chamberIntegral (field : Field ℝ) := ∫ beta in (0 : ℝ)..(Real.pi/2),
  ∫ label in (0 : ℝ)..(Real.pi/6), field beta label

def physicalMass (dim : ℕ) (center : PhysicalCenter) : Prop :=
  let geometry := physicalGeometry dim (physicalPoint center)
  let calibration := if dim = 4 then 16 * Real.pi ^ 4 else 8 * Real.pi ^ 5
  let moment := positiveIntegral (Real.pi/2) (Real.pi/6)
  ENNReal.ofReal calibration * moment (fun beta label => (geometry beta label).density) ≤
    ENNReal.ofReal (if dim = 4 then 60 else 42) ∧
  ENNReal.ofReal calibration * moment (fun beta label => (geometry beta label).density * (geometry beta label).trace ^ 2) <
    ENNReal.ofReal (((if dim = 4 then 4 else 3) / 10 ^ 12) ^ 2)

def normalizedPhysical (dim : ℕ) (points : Field (Vec 4)) (beta label : ℝ) : ℝ × ℝ × SqMat 2 :=
  let geom := physicalGeometry dim points beta label
  let rad := Real.sin beta
  let mass := geom.density / (rad ^ 4 * Real.cos beta ^ (dim - 1) * Real.cos (3 * label))
  let coord : SqMat 2 := Matrix.diagonal ![1,rad⁻¹]
  (mass,geom.potential,mass • (coord * geom.metric * coord)⁻¹)

def coefficientIncrements (dim : ℕ) (center : PhysicalCenter) (beta label : ℝ) : Fin 8 → ℝ :=
  let base := normalizedPhysical dim (fun xx zz => (physicalFrame center xx zz).1) beta label
  let graph := normalizedPhysical dim (physicalPoint center) beta label
  let strip := Real.cos beta * Real.sin (3 * label) * Real.cos (3 * label)
  let diff := graph.2.2 - base.2.2
  let cov := graph.2.2⁻¹ - base.2.2⁻¹
  ![graph.1 / base.1 - 1, graph.2.1 - base.2.1, diff 0 0, diff 0 1 / strip, diff 1 1,
    cov 0 0, cov 0 1 / strip, cov 1 1]

def physicalTable (dim : ℕ) (center : PhysicalCenter) : Prop :=
  (∀ row col, (center.changeTable row col 1).2 ≤ if dim = 4 then 310615361 else 337362447) ∧
  ∀ beta label, interior beta label →
    (physicalGeometry dim (fun xx zz => (physicalFrame center xx zz).1) beta label).potential ≤
      (if dim = 4 then 4096 else 1024) ∧
    ∀ row col, native center.baseStretch (Real.sin beta ^ 2) ∈
      Icc ((row.val : ℝ) / 256) ((row.val + 1 : ℝ) / 256) →
    Real.sin (3 * label) ^ 2 ∈ Icc ((col.val : ℝ) / 64) ((col.val + 1 : ℝ) / 64) →
    ∀ field, let bounds := center.changeTable row col field
      coefficientIncrements dim center beta label field ∈ Icc ((bounds.1 : ℝ) / 2^20) ((bounds.2 : ℝ) / 2^20)

structure Form where
  principal : SqMat 2
  linear : Coords 2
  potential : ℝ

def Form.eval (form : Form) (vel : Coords 2) (value : ℝ) :=
  quadratic form.principal vel + 2 * value * (form.linear ⬝ᵥ vel) - form.potential * value ^ 2

def formOf (density : Coords 2 → ℝ → ℝ) : Form :=
  let unit : Fin 2 → Coords 2 := fun axis => Pi.single axis 1
  let polar := fun first second => (density (unit first + unit second) 0 -
    density (unit first) 0 - density (unit second) 0) / 2
  ⟨Matrix.of polar, fun axis => (density (unit axis) 1 - density (unit axis) 0 - density 0 1) / 2,
    -density 0 1⟩

def shiftedForm (data : MovingData) (param shift logq label : ℝ) : Form :=
  let points := angularSlice data param
  let sl := measureSlice points param logq label
  let sq := 1 + sl.speed ^ 2
  let sumCurv := ∑ index, sl.curv index
  let bZ := deriv (fun zz => (measureSlice points param logq zz).speed) label
  formOf fun vel value =>
    let time := vel 0 - sl.drift * vel 1
    sl.jac * √sq * (time ^ 2 / sq ^ 2 + vel 1 ^ 2 / (sq * sl.length ^ 2) -
      2 * sumCurv * sl.speed * value * time / sq + 2 * sl.speed * bZ * value * vel 1 / (sq * sl.length ^ 2) +
      (sumCurv ^ 2 - (∑ index, sl.curv index ^ 2) - 4) * value ^ 2 +
      shift * (value ^ 2 + time ^ 2 / sq + vel 1 ^ 2 / sl.length ^ 2))

def amplified (form : Form) (gamma : ℝ) : Form :=
  ⟨Matrix.of (fun first second => (if first = second then 1 else gamma) * form.principal first second),
    ![gamma * form.linear 0, form.linear 1], form.potential⟩

def spectralCase (low high : ℝ) :=
  (∃ index : Fin 128, low = index.val / (16384 : ℝ) ∧ high = (index.val + 1 : ℝ) / 16384) ∨
    ∃ dim : ℕ, Even dim ∧ 8 ≤ dim ∧ dim ≤ 384 ∧ low = 3 / ((dim : ℝ) - 1) ∧ high = low

def leftCut (upper : ℝ) : ℝ := if upper ≤ 1/16 then 11/50 else 1/8
def tailExponent (upper : ℝ) : ℝ := if upper ≤ 1/512 then 4 else if upper ≤ 1/16 then 8 else 12

def inverseBranch (data : MovingData) (param : ℝ) : Prop :=
  ∀ label ∈ Icc (0 : ℝ) (Real.pi/6),
    targetSq data param 0 label = 1 ∧ targetSq data param 1 label = 0 ∧
    ∀ radial ∈ Icc (0 : ℝ) 1, derivWithin (fun arg => targetSq data param arg label) (Icc 0 1) radial ≤ -1/1024

def branchNorm (data : MovingData) (param : ℝ) : Prop :=
  ∀ logq label : ℝ, label ∈ Ioo (0 : ℝ) (Real.pi/6) →
    let form := amplified (shiftedForm data param (-1/256) logq label) (timeRate param logq)
    let sl := measureSlice (angularSlice data param) param logq label
    sl.length ^ 2 ∈ Icc (1/256 : ℝ) 256 ∧ sl.jac * √(1 + sl.speed ^ 2) ∈ Icc (1/256 : ℝ) 256 ∧
    1 + sl.speed ^ 2 ≤ 256 ∧ sl.drift ^ 2 ≤ 256 ∧
    (∀ index, (∑ col, |form.principal index col|) + |form.linear index| < 4096) ∧
    |form.potential| + (∑ col, |form.linear col|) < 4096

def tailTests (data : MovingData) (param upper : ℝ) : Prop :=
  ∀ logq label : ℝ, label ∈ Ioo (0 : ℝ) (Real.pi/6) → ∀ left : Bool,
    let cut := leftCut upper
    let exponent := tailExponent upper
    (if left then Real.exp logq ≤ cut else 16 ≤ Real.exp logq) →
    let form := amplified (shiftedForm data param (-1/256) logq label) (timeRate param logq)
    let mat := form.principal - Matrix.diagonal (if left then ![1/4,0] else ![0,1/2])
    mat.PosDef ∧ form.potential + quadratic mat⁻¹ form.linear ≤
      if left then exponent / 4 * ((3 - 5 * cut ^ 2) / (cut * √(cut ^ 2 + upper)) - exponent) else 9

inductive Mesh where
  | cylinder
  | physical (axialDim : ℕ)
  deriving DecidableEq

def Mesh.rows : Mesh → ℕ | .cylinder => 256 | .physical _ => 512
def Mesh.cols : Mesh → ℕ | .cylinder => 56 | .physical _ => 128
def Mesh.faces : Mesh → ℕ | .cylinder => 28472 | .physical _ => 130432

structure Cell (mesh : Mesh) where
  row : Fin mesh.rows
  col : Fin mesh.cols
  deriving Fintype

def Cell.weight {mesh} (cell : Cell mesh) (time angle : ℝ) :=
  let radial := match mesh with
    | .cylinder => 1
    | .physical dim => if cell.row.val = 0 then time ^ 4 else if cell.row.val + 1 = mesh.rows then
        (1 - time) ^ (dim - 1) else 1
  radial * (if cell.col.val + 1 = mesh.cols then 1 - angle else 1)

def Cell.average {mesh} (cell : Cell mesh) (field : Field ℝ) :=
  squareIntegral (fun time angle => cell.weight time angle * field time angle) / squareIntegral cell.weight

def Cell.present {mesh} (cell : Cell mesh) (face : Fin 4) : Bool :=
  if face = 0 then mesh = .cylinder ∨ cell.row.val > 0
  else if face = 1 then mesh = .cylinder ∨ cell.row.val + 1 < mesh.rows
  else if face = 2 then true else cell.col.val + 1 < mesh.cols

def Cell.shape {mesh} (cell : Cell mesh) (face : Fin 4) (time angle : ℝ) : ℝ :=
  if !cell.present face then 0 else
  match face.val with
  | 0 => (time - 1) / (match mesh with | .physical dim => if cell.row.val + 1 = mesh.rows then (dim : ℝ) else 1 | _ => 1)
  | 1 => time / (if mesh ≠ .cylinder ∧ cell.row.val = 0 then 5 else 1)
  | 2 => (angle - 1) / (if cell.col.val + 1 = mesh.cols then 2 else 1)
  | _ => angle

def faceAxis (face : Fin 4) : Fin 2 := if face.val < 2 then 0 else 1

def Cell.faceId {mesh} (cell : Cell mesh) (face : Fin 4) : Option ℕ :=
  if !cell.present face ∨ (face = 2 ∧ cell.col.val = 0) then none else
  let row := cell.row.val
  let col := cell.col.val
  let cols := mesh.cols
  let stride := 2 * cols - 1
  match mesh with
  | .cylinder => some <| match face.val with
    | 0 => row * stride + col | 1 => (row + 1) * stride + col
    | 2 => row * stride + cols + col - 1 | _ => row * stride + cols + col
  | .physical _ => some <| match face.val with
    | 0 => (row - 1) * stride + cols - 1 + col | 1 => row * stride + cols - 1 + col
    | 2 => row * stride + col - 1 | _ => row * stride + col

def localGram {mesh} (cell : Cell mesh) (field : Field Form) : SqMat 4 := Matrix.of fun first second =>
  cell.average fun time angle => cell.shape first time angle * cell.shape second time angle *
    (field time angle).principal⁻¹ (faceAxis first) (faceAxis second)

structure LocalBounds where
  variance : ℝ
  driftBound : ℝ
  upperPot : ℝ
  useUpper : Bool
  oscillation : ℝ
  tau : ℝ
  eta : ℝ
  gramUpper : SqMat 4

def LocalBounds.pot (bounds : LocalBounds) (field : Field Form) : Field ℝ := fun time angle =>
  if bounds.useUpper then bounds.upperPot else (field time angle).potential

def LocalBounds.valid {mesh} (bounds : LocalBounds) (cell : Cell mesh) (field : Field Form) : Prop :=
  let pot := bounds.pot field
  let mean := cell.average pot
  let diag := fun axis : Fin 2 => if mesh ≠ .cylinder then (1/2 : ℝ) else
    if axis = 1 ∧ cell.col.val + 1 = mesh.cols then 3/16 else 1/8
  (∀ time angle, unitSquare time angle → let form := field time angle
    form.principal.PosDef ∧ form.potential ≤ bounds.upperPot ∧
    quadratic form.principal⁻¹ form.linear ≤ bounds.driftBound ∧
    ∀ vec, quadratic form.principal⁻¹ vec ≤ bounds.variance * ∑ index, vec index ^ 2 / diag index) ∧
  (∃ bound : ℝ, ∀ time angle, unitSquare time angle → let form := field time angle
    |form.potential| ≤ bound ∧ ∀ idx, |form.linear idx| ≤ bound) ∧
  0 ≤ bounds.driftBound ∧ 0 < bounds.variance ∧ 0 ≤ bounds.oscillation ∧
  cell.average (fun xx zz => (pot xx zz - mean) ^ 2) ≤ bounds.oscillation ^ 2 ∧
  0 ≤ bounds.tau ∧ (bounds.tau = 0 → bounds.oscillation = 0) ∧
  0 < bounds.eta ∧ bounds.eta ≤ 1 - 2 * √(bounds.variance * bounds.driftBound) -
    bounds.variance * max 0 bounds.upperPot - bounds.oscillation ^ 2 * bounds.variance / bounds.tau ∧
  bounds.gramUpper.PosDef ∧ (bounds.gramUpper - localGram cell field).PosSemidef

def localSchur {mesh} (bounds : LocalBounds) (cell : Cell mesh) (field : Field Form) : ℝ × SqMat 4 :=
  let offset : Coords 4 := fun face => if cell.present face then 1 - (cell.average fun time angle =>
    let form := field time angle
    cell.shape face time angle * (form.principal⁻¹.mulVec form.linear) (faceAxis face)) / bounds.eta else 0
  let principal := bounds.eta • bounds.gramUpper⁻¹
  let coupled := principal.mulVec offset
  let cost := cell.average (bounds.pot field) + bounds.tau + (cell.average fun xx zz =>
    let form := field xx zz
    quadratic form.principal⁻¹ form.linear) / bounds.eta
  let pivot := (offset ⬝ᵥ coupled) - cost
  (pivot, Matrix.of fun first second => squareIntegral cell.weight *
    (principal first second - coupled first * coupled second / pivot))

def assembledFaces {mesh} (blocks : Cell mesh → SqMat 4) : SqMat mesh.faces := Matrix.of fun first second =>
  ∑ cell : Cell mesh, ∑ row : Fin 4, ∑ col : Fin 4,
    if cell.faceId row = some first.val ∧ cell.faceId col = some second.val then blocks cell row col else 0

def lowerInertia {size : ℕ} (matrix : SqMat size) (negative : ℕ) : Prop :=
  ∃ basis : SqMat size, basis.det ≠ 0 ∧ (basisᵀ * matrix * basis -
    Matrix.diagonal (fun index : Fin size => if index.val < negative then (-1 : ℝ) else 1)).PosSemidef

structure Flux where
  radial : Fin 257 → Fin 56 → ℝ
  angular : Fin 256 → Fin 57 → ℝ

def cylinderCellForm (data : MovingData) (param ref upper shift : ℝ) (flux : Flux)
    (adjust : Bool) (cell : Cell .cylinder) (time angle : ℝ) : Form :=
  let start := Real.log (leftCut upper)
  let dx := (Real.log 16 - start) / 256
  let dz := Real.pi / (6 * 56)
  let xx := start + dx * (cell.row.val + time)
  let zz := dz * (cell.col.val + angle)
  let gamma := timeRate param xx
  let mc := fun arg => timeWeight ref arg / timeRate ref arg
  let rho := Real.cos (3 * zz)
  let omega := cell.weight time angle
  let transport := (param - ref) * (6 * Real.exp (2 * xx) - 3) /
    (2 * (Real.exp (2 * xx) + param) * (Real.exp (2 * xx) + ref))
  let original := shiftedForm data param shift xx zz
  let bare := mc xx * dx
  let unadjusted := formOf fun vel value => bare * dz * rho / omega * original.eval
    ![gamma * (vel 0 / dx - transport * value), vel 1 / dz] value
  let xface := fun (index : Fin 257) => if index = 0 then
    -tailExponent upper / 4 * mc start * timeRate param start * dz else
    if index.val = 256 then 0 else flux.radial index cell.col
  let zface := fun (index : Fin 57) => if index.val = 0 ∨ index.val = 56 then 0 else flux.angular cell.row index
  let left := xface cell.row.castSucc
  let right := xface cell.row.succ
  let bottom := zface cell.col.castSucc
  let top := zface cell.col.succ
  let focal := cell.col.val + 1 = 56
  let vx := rho * (left + time * (right-left))
  let vz := bare * (if focal then (1-angle)^2 * bottom else bottom + angle * (top-bottom))
  let div := rho * (right-left) + bare * (if focal then -2 * (1-angle) * bottom else top-bottom)
  if adjust then ⟨unadjusted.principal, unadjusted.linear - ![vx/omega,vz/omega], unadjusted.potential + div/omega⟩
  else unadjusted

def lowerFaces (mesh : Mesh) (fields : Cell mesh → Field Form) : Prop :=
  ∃ bounds : Cell mesh → LocalBounds,
    (∀ cell, (bounds cell).valid cell (fields cell) ∧ 0 < (localSchur (bounds cell) cell (fields cell)).1) ∧
    lowerInertia (assembledFaces fun cell => (localSchur (bounds cell) cell (fields cell)).2) 2

def trialHat (cell : Cell .cylinder) (node : Fin 14280) (time angle : ℝ) : ℝ :=
  let row := node.val / 56 + 1
  let col := node.val % 56 + 1
  (if row = cell.row.val then 1-time else if row = cell.row.val+1 then time else 0) *
  (if col = cell.col.val then 1-angle else if col = cell.col.val+1 then angle else 0)

def cellBilinear (form : Field Form) (weight first second : Field ℝ) : ℝ :=
  squareIntegral fun xx zz =>
    let vel := fun (field : Field ℝ) axis => derivAxis axis field xx zz
    let localForm := form xx zz
    weight xx zz / 2 * (localForm.eval (vel first + vel second) (first xx zz + second xx zz) -
      localForm.eval (vel first) (first xx zz) - localForm.eval (vel second) (second xx zz))

def nodalTrial (fields : Cell .cylinder → Field Form) : SqMat 14280 := Matrix.of fun first second =>
  -(∑ cell : Cell .cylinder, cellBilinear (fields cell) cell.weight (trialHat cell first) (trialHat cell second))

def movingMatrices (data : MovingData) (param upper : ℝ) : Prop :=
  ∃ ref : ℝ, 0 ≤ ref ∧ ∃ flux : Flux,
    lowerFaces .cylinder (cylinderCellForm data param ref upper (-1/256) flux true) ∧
    lowerInertia (nodalTrial (cylinderCellForm data param ref upper (1/256) flux false)) 14278

def physicalCellForm (dim : ℕ) (center : PhysicalCenter) (alpha shift : ℝ)
    (cell : Cell (.physical dim)) (time angle : ℝ) : Form :=
  let xx := (cell.row.val + time) / 512
  let zz := (cell.col.val + angle) / 128
  let beta := 2 * Real.arctan xx
  let label := 2 / 3 * Real.arctan zz
  let db := 2 / (512 * (1 + xx ^ 2))
  let dz := 2 / (3 * 128 * (1 + zz ^ 2))
  let geometry := physicalGeometry dim (physicalPoint center) beta label
  formOf fun vel value => geometry.density * db * dz / cell.weight time angle *
    (quadratic geometry.metric⁻¹ ![vel 0 / db,vel 1 / dz] -
      (alpha * geometry.potential + shift) * value ^ 2)

def physicalLower (dim : ℕ) (center : PhysicalCenter) :=
  lowerFaces (.physical dim) (physicalCellForm dim center (257/255) 2) ∧
  lowerFaces (.physical dim) (physicalCellForm dim center (65/63) 0)

def trialSamples (dim : ℕ) (index : Fin 2) : Fin 17 → ℝ :=
  if dim = 4 then if index = 0 then ![0,2,6,13,22,34,53,83,111,124,128,126,119,106,88,63,27]
    else ![-1,2,7,15,25,38,58,90,118,128,128,120,104,80,45,-7,-91]
  else if index = 0 then ![0,2,6,13,22,35,54,85,112,124,128,125,118,105,86,59,22]
    else ![-1,2,7,15,25,38,59,91,118,128,127,119,103,78,42,-13,-105]

def physicalTrial (dim : ℕ) (center : PhysicalCenter) (index : Fin 2) (beta label : ℝ) :=
  let xx := native center.baseStretch (Real.sin beta ^ 2)
  Real.sin (3 * label) * ∑ node : Fin 17, trialSamples dim index node * max 0 (1 - |16 * xx - node.val|)

def physicalTrialGram (dim : ℕ) (center : PhysicalCenter) (alpha shift : ℝ) : SqMat 2 :=
  Matrix.of fun first second => chamberIntegral fun beta label =>
    let geom := physicalGeometry dim (physicalPoint center) beta label
    let height := physicalTrial dim center
    let vel := fun index axis => derivAxis axis (height index) beta label
    geom.density * ((vel first ⬝ᵥ geom.metric⁻¹.mulVec (vel second)) -
      (alpha * geom.potential + shift) * height first beta label * height second beta label)

def trialRange (dim : ℕ) (shifted : Bool) : Fin 3 → ℤ × ℤ :=
  if dim = 4 then if shifted then ![(-1739,-1356),(-205,112),(-415,-49)]
    else ![(-1783,-1403),(-179,137),(-462,-97)]
  else if shifted then ![(-985,-786),(-112,58),(-246,-37)]
    else ![(-994,-797),(-95,72),(-264,-55)]

def physicalTrials (dim : ℕ) (center : PhysicalCenter) : Prop := ∀ shifted : Bool,
  let mat := physicalTrialGram dim center (if shifted then 255/257 else 63/65) (if shifted then -2 else 0)
  let entries := ![mat 0 0, mat 1 0, mat 1 1]
  ∀ index, let limits := trialRange dim shifted index
    3 * entries index ∈ Icc (limits.1 : ℝ) (limits.2 : ℝ)

def modeMatrix (profile : Profile) : SqMat 31 := Matrix.of fun site mode =>
  cheb mode (2 * (profile.sites site : ℝ) - 1)

def angleCeiling (profile : Profile) : Prop :=
  let coeff := fun mode band (index : Fin 525) => if index.val < min (3 * (band : Fin 96).val) 14 then 0
    else ((modeMatrix profile)⁻¹.mulVec fun site => (profile.ordinates site band index : ℝ)) mode
  (∑ mode : Fin 31, ((4 : ℝ) ^ mode.val - ((4 : ℝ) ^ mode.val)⁻¹) / 2 *
    ∑ band : Fin 96, Finset.univ.sup' Finset.univ_nonempty (fun index => |coeff mode band index|)) ≤ 501/1024

structure SmallChecks (dim : ℕ) (center : PhysicalCenter) : Prop where
  base : baseBounds dim center
  pairs : baseChord dim center
  graph : physicalBounds dim center
  mass : physicalMass dim center
  coefficients : physicalTable dim center
  faces : physicalLower dim center
  trials : physicalTrials dim center

end Cartan

import Cartan.Lib.BindingDiagonalTrace

noncomputable section

namespace Cartan.BindingWeylJetAlgebra

abbrev Coeff := ℝ × ℝ

def componentX (first second : ℝ) (weight : Coeff) := weight.1 * first + weight.2 * (2 * first * second)
def componentY (first second : ℝ) (weight : Coeff) := weight.1 * second + weight.2 * (first ^ 2 - second ^ 2)

def pairing (radial cubic : ℝ) (left right : Coeff) :=
  radial * left.1 * right.1 + cubic * (left.1 * right.2 + left.2 * right.1) + radial ^ 2 * left.2 * right.2

theorem pairing_eq (first second : ℝ) (left right : Coeff) :
    pairing (first ^ 2 + second ^ 2) (3 * first ^ 2 * second - second ^ 3) left right =
      componentX first second left * componentX first second right + componentY first second left * componentY first second right := by
  unfold pairing componentX componentY; ring

structure Jet where
  value : ℝ
  grad : Coeff
  firstGrad : Coeff
  secondGrad : Coeff

def hessXX (first second : ℝ) (jet : Jet) :=
  jet.grad.1 + 2 * second * jet.grad.2 + componentX first second jet.firstGrad * first +
    componentX first second jet.secondGrad * (2 * first * second)
def hessXY (first second : ℝ) (jet : Jet) :=
  2 * first * jet.grad.2 + componentX first second jet.firstGrad * second +
    componentX first second jet.secondGrad * (first ^ 2 - second ^ 2)
def hessYX (first second : ℝ) (jet : Jet) :=
  2 * first * jet.grad.2 + componentY first second jet.firstGrad * first +
    componentY first second jet.secondGrad * (2 * first * second)
def hessYY (first second : ℝ) (jet : Jet) :=
  jet.grad.1 - 2 * second * jet.grad.2 + componentY first second jet.firstGrad * second +
    componentY first second jet.secondGrad * (first ^ 2 - second ^ 2)

def lap (radial cubic : ℝ) (jet : Jet) :=
  2 * jet.grad.1 + pairing radial cubic jet.firstGrad (1, 0) + pairing radial cubic jet.secondGrad (0, 1)

def hessOn (radial cubic : ℝ) (jet : Jet) (weight : Coeff) :=
  jet.grad.1 * pairing radial cubic weight weight +
  2 * jet.grad.2 * pairing radial cubic (radial * weight.2, weight.1) weight +
  pairing radial cubic jet.firstGrad weight * pairing radial cubic (1, 0) weight +
  pairing radial cubic jet.secondGrad weight * pairing radial cubic (0, 1) weight

theorem lap_eq (first second : ℝ) (jet : Jet) :
    lap (first ^ 2 + second ^ 2) (3 * first ^ 2 * second - second ^ 3) jet =
      hessXX first second jet + hessYY first second jet := by
  simp only [lap, pairing_eq, hessXX, hessYY, componentX, componentY]; ring

theorem hessOn_eq (first second : ℝ) (jet : Jet) (weight : Coeff) :
    hessOn (first ^ 2 + second ^ 2) (3 * first ^ 2 * second - second ^ 3) jet weight =
      hessXX first second jet * componentX first second weight ^ 2 +
      (hessXY first second jet + hessYX first second jet) * componentX first second weight * componentY first second weight +
      hessYY first second jet * componentY first second weight ^ 2 := by
  simp only [hessOn, pairing_eq, hessXX, hessXY, hessYX, hessYY, componentX, componentY]; ring

def determinant (radial cubic : ℝ) (axial height : Jet) :=
  1 + pairing radial cubic axial.grad axial.grad + pairing radial cubic height.grad height.grad +
  pairing radial cubic axial.grad axial.grad * pairing radial cubic height.grad height.grad -
  pairing radial cubic axial.grad height.grad ^ 2

def contract (radial cubic : ℝ) (axial height item : Jet) :=
  (1 + pairing radial cubic axial.grad axial.grad + pairing radial cubic height.grad height.grad) * lap radial cubic item -
    hessOn radial cubic item axial.grad - hessOn radial cubic item height.grad

theorem contract_eq (first second : ℝ) (axial height item : Jet) :
    contract (first ^ 2 + second ^ 2) (3 * first ^ 2 * second - second ^ 3) axial height item =
    (1 + componentY first second axial.grad ^ 2 + componentY first second height.grad ^ 2) * hessXX first second item -
    (componentX first second axial.grad * componentY first second axial.grad +
      componentX first second height.grad * componentY first second height.grad) * (hessXY first second item + hessYX first second item) +
    (1 + componentX first second axial.grad ^ 2 + componentX first second height.grad ^ 2) * hessYY first second item := by
  simp only [contract, pairing_eq, lap_eq, hessOn_eq]; ring

def axialNormal (radial cubic : ℝ) (height : Jet) := pairing radial cubic (1,0) height.grad - height.value
def heightNormal (radial cubic : ℝ) (axial : Jet) := axial.value - pairing radial cubic (1,0) axial.grad
def planeNormal (radial cubic : ℝ) (axial height : Jet) : Coeff :=
  let lower := axialNormal radial cubic height
  let upper := heightNormal radial cubic axial
  (-lower * axial.grad.1 - upper * height.grad.1, -lower * axial.grad.2 - upper * height.grad.2)

def normalSq (radial cubic : ℝ) (axial height : Jet) :=
  pairing radial cubic (planeNormal radial cubic axial height) (planeNormal radial cubic axial height) +
    axialNormal radial cubic height ^ 2 + heightNormal radial cubic axial ^ 2

def traceValue (dim : ℕ) (radial cubic : ℝ) (axial height : Jet) :=
  (Real.sqrt (normalSq radial cubic axial height))⁻¹ *
    ((determinant radial cubic axial height)⁻¹ *
      (axialNormal radial cubic height * contract radial cubic axial height axial +
       heightNormal radial cubic axial * contract radial cubic axial height height) -
     3 * (planeNormal radial cubic axial height).1 - (dim - 1 : ℕ) * axialNormal radial cubic height / axial.value)

theorem gap_sum (first second scale : ℝ) (weight : Coeff) (regular : BindingDiagonalTrace.regularPair !₂[first, second]) :
    (∑ index : Fin 3, -(gap (![scale * componentX first second weight, scale * componentY first second weight, 0, 0] : Fin 4 → ℝ) index /
      gap (![first, second, 0, 0] : Fin 4 → ℝ) index)) = -3 * scale * weight.1 := by
  have hw₀ := regular 0
  have hw₁ := regular 1
  have hw₂ := regular 2
  simp [gap] at hw₀ hw₁ hw₂
  have hs : √(3:ℝ) ^ 2 = 3 := by norm_num
  have hplus : componentX first second weight + √3 * componentY first second weight =
      (first + √3 * second) * (weight.1 + weight.2 * (√3 * first - second)) := by
    unfold componentX componentY; linear_combination -weight.2 * first * second * hs
  have hminus : componentX first second weight - √3 * componentY first second weight =
      (first - √3 * second) * (weight.1 + weight.2 * (-√3 * first - second)) := by
    unfold componentX componentY; linear_combination -weight.2 * first * second * hs
  have hfirst : componentX first second weight = first * (weight.1 + weight.2 * (2 * second)) := by
    unfold componentX; ring
  rw [Fin.sum_univ_three]
  change -(scale * componentX first second weight / first) +
    -((scale * componentX first second weight + √3 * (scale * componentY first second weight)) / (first + √3 * second)) +
    -((scale * componentX first second weight - √3 * (scale * componentY first second weight)) / (first - √3 * second)) = _
  rw [show scale * componentX first second weight + √3 * (scale * componentY first second weight) =
    scale * (componentX first second weight + √3 * componentY first second weight) by ring,
    show scale * componentX first second weight - √3 * (scale * componentY first second weight) =
    scale * (componentX first second weight - √3 * componentY first second weight) by ring, hplus, hminus, hfirst]
  have cancel (den term : ℝ) (hn : den ≠ 0) : scale * (den * term) / den = scale * term := by
    field_simp
  rw [cancel _ _ hw₀, cancel _ _ hw₁, cancel _ _ hw₂]; ring

end Cartan.BindingWeylJetAlgebra

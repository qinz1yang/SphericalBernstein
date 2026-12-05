import Cartan.Defs

namespace Cartan.FoldedMeridian

structure SignedSection (curve : ℝ → Vec 3) : Prop where
  contDiffAt : ∀ label ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6), ContDiffAt ℝ 2 curve label
  norm_eq_one : ∀ label ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6), ‖curve label‖ = 1
  reflect : ∀ label : ℝ, curve (-label) = !₂[curve label 0, -(curve label 1), -(curve label 2)]

end Cartan.FoldedMeridian

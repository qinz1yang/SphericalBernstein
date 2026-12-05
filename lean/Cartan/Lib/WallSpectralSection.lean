import Cartan.Lib.CartanOrbitSection

noncomputable section

namespace Cartan.Polar

def spectralSection (dim : ℕ) (point : Cartan.Round.Space (dim + 6)) : Cartan.Round.Space 4 :=
  let blocks := Cartan.coordinates dim point
  let matrix := blocks.snd.fst
  let values := (Matrix.isHermitian_iff_isSymm.mpr matrix.property.1).eigenvalues
  !₂[(values 0 - values 1) / Real.sqrt 2, (values 0 + values 1 - 2 * values 2) / Real.sqrt 6,
     ‖blocks.fst‖, blocks.snd.snd]

end Cartan.Polar

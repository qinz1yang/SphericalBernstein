import Cartan.Lib.RoundPatchCalculus

noncomputable section

namespace Cartan.Round

def join {left right : ℕ} (front : Space left) (back : Space right) : Space (left + right) :=
  WithLp.toLp 2 (Fin.addCases (fun index => front index) (fun index => back index))

def nonaxial (dim : ℕ) (point : Space (dim + 6)) : Space 6 :=
  WithLp.toLp 2 (fun index => point (Fin.natAdd dim index))

def appendReal {dim : ℕ} (vector : Space dim) (value : ℝ) : Space (dim + 1) :=
  WithLp.toLp 2 (Fin.snoc (fun index => vector index) value)

def horizontal (point : Space 7) : Space 6 := WithLp.toLp 2 (fun index => point index.castSucc)

def axial (point : Space 7) : ℝ := point (Fin.last 6)

def axisReflection (point : Space 7) : Space 7 := appendReal (horizontal point) (-axial point)

end Cartan.Round

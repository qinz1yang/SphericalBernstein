-- Adapted from code by Zhengyang Zhang (Apache-2.0)
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Function.Jacobian
import Cartan.Lib.EuclidVarLipschitz

/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/



open Function MeasureTheory Module Set
open scoped ENNReal NNReal

namespace Cartan.EuclidVar.Analysis.GeometricMeasure.AreaFormula

noncomputable def areaJacobian
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (y : E) : ℝ :=
  (fderiv ℝ f y).normDet

end Cartan.EuclidVar.Analysis.GeometricMeasure.AreaFormula

-- Adapted from `DeGiorgi/Common.lean` of DeGiorgi (Scott Armstrong and Julia Kempe, https://github.com/scottnarmstrong/DeGiorgi, commit 4c1b307, Apache-2.0)
-- Modified 2026-04-28: updated internal import paths for project namespace

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Density


/-!
# Common Prelude

This module is the shared prelude for the De Giorgi development.

Policy:

- imports come directly from `Mathlib`;
- declarations in this directory live under `DeGiorgi`;
- shared opens and scoped notations live here so the theorem files stay small.
-/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace DeGiorgi

end DeGiorgi

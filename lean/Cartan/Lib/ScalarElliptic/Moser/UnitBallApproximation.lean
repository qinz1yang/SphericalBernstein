-- Adapted from `DeGiorgi/UnitBallApproximation.lean` of DeGiorgi (Scott Armstrong and Julia Kempe, https://github.com/scottnarmstrong/DeGiorgi, commit 4c1b307, Apache-2.0)
-- Modified 2026-04-28: updated internal import paths for project namespace

import Cartan.Lib.ScalarElliptic.Moser.UnitBallApproximationCore


/-!
# Chapter 02: Unit-Ball Approximation

This module is the public entry point for the unit-ball approximation results.

It re-exports the detailed implementation from
`DeGiorgi.UnitBallApproximationCore`, so downstream files can import the
approximation material without depending on the internal proof layout.
-/

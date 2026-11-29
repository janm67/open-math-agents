import Mathlib

/-!
# Lebesgue's universal covering problem

Find the convex shape of smallest area in the plane that can cover every planar set of
diameter one. A shape covers a set if it contains a congruent copy of it, that is, an image
of the set under an isometry of the plane (rotations, translations and reflections).

A convex set is a universal cover if it covers every set of diameter one. The problem asks
for a universal cover of least area. The statement below asserts that a least-area universal
cover exists; the open part of the problem is to determine it (and its area), which the
source leaves open: the best bounds it reports for the minimum area are roughly 0.832 from
below and 0.8440935 from above.

Conventions (standard reading of the source):
* the plane is `EuclideanSpace ℝ (Fin 2)` and area is its Lebesgue measure `volume`;
* `Metric.diam X = 1` forces `X` to be bounded (an unbounded set has `Metric.diam` zero), so
  the sets quantified over are exactly the planar sets of diameter one;
* congruent copies are images under `IsometryEquiv`, the isometries of the plane.

Source: https://en.wikipedia.org/wiki/Lebesgue's_universal_covering_problem
Credit: @janm67
-/

namespace OMA.S_wp_lebesgue_s_universal_covering_problem

open MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `C` covers `X` if `C` contains a congruent copy of `X`. -/
def Covers (C X : Set Plane) : Prop :=
  ∃ φ : Plane ≃ᵢ Plane, φ '' X ⊆ C

/-- A convex set that covers every planar set of diameter one. -/
def IsUniversalCover (C : Set Plane) : Prop :=
  Convex ℝ C ∧ ∀ X : Set Plane, Metric.diam X = 1 → Covers C X

theorem main :
    ∃ C : Set Plane, IsUniversalCover C ∧
      ∀ D : Set Plane, IsUniversalCover D → volume C ≤ volume D := by
  sorry

end OMA.S_wp_lebesgue_s_universal_covering_problem

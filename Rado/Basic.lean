module

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-! The square and ratio definitions below are adapted from Formal Conjectures.
The bound and the subsequent auxiliary definitions are local to this project. -/
@[expose] public section
noncomputable section
open MeasureTheory

namespace RadoCoveringProblem

/-- An axis-parallel square in the plane, given by its lower-left corner `(x, y)` and its side
length `side > 0`. -/
structure Square where
  /-- The $x$-coordinate of the lower-left corner. -/
  x : ℝ
  /-- The $y$-coordinate of the lower-left corner. -/
  y : ℝ
  /-- The side length. -/
  side : ℝ
  side_pos : 0 < side

/-- The set of points of a square, as a closed square. -/
def Square.toSet (S : Square) : Set (ℝ × ℝ) :=
  Set.Icc S.x (S.x + S.side) ×ˢ Set.Icc S.y (S.y + S.side)

/-- The area of a square. -/
def Square.area (S : Square) : ℝ := S.side ^ 2

/-- Two squares are interior-disjoint if their intersection has area zero (they may touch along
their boundaries). -/
def Square.InteriorDisjoint (S T : Square) : Prop :=
  volume (S.toSet ∩ T.toSet) = 0

/-- The area of the union of a finite family of squares. -/
noncomputable def unionArea {ι : Type} (F : Finset ι) (S : ι → Square) : ENNReal :=
  volume (⋃ i ∈ F, (S i).toSet)

/-- The largest total area of a subfamily of pairwise interior-disjoint squares. -/
noncomputable def maxDisjointArea {ι : Type} (F : Finset ι) (S : ι → Square) : ℝ :=
  sSup {a | ∃ D ⊆ F, (∀ i ∈ D, ∀ j ∈ D, i ≠ j → (S i).InteriorDisjoint (S j)) ∧
    a = ∑ i ∈ D, (S i).area}

/-- The values of `maxDisjointArea` over all finite families of axis-parallel squares whose union
has area one. By scaling, these are exactly the ratios of the largest disjoint-subfamily area to
the area of the union. -/
noncomputable def radoRatios : Set ℝ :=
  {r | ∃ (ι : Type) (F : Finset ι) (S : ι → Square),
    unionArea F S = 1 ∧ r = maxDisjointArea F S}

/-- Rado's constant: the infimum of the largest disjoint-subfamily area over all families of
axis-parallel squares of total area one. -/
noncomputable def radoConstant : ℝ := sInf radoRatios


/-- The area of a square, as a set, is the square of its side length. -/
theorem Square.volume_toSet (S : Square) : volume S.toSet = ENNReal.ofReal S.area := by
  rw [Square.toSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    Square.area, sq, ENNReal.ofReal_mul S.side_pos.le]
  ring_nf


def D : ℝ := 647/81

def H (a c d : ℝ) : ℝ := a+c+d - (a+c+d)^2/2 + d^2/2 + a*c

def Good (a c d : ℝ) : Prop :=
  H a c d < 41/162 - 189/50000 + 3/2 * (max (3/50-d) 0)^2 + 9/100 * min a c

def Near (S : Square) : Prop :=
  S.side ≤ 1 ∧ S.x ≤ 2 ∧ 1 ≤ S.x+S.side ∧ S.y ≤ 2 ∧ 1 ≤ S.y+S.side

def Cap (q : ℝ) : Prop := 0 ≤ q ∧ q ≤ 17/50

end RadoCoveringProblem


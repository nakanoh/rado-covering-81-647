module

public import Rado.Measure.Area

/-!
# Four strips and the missing area

The two cuts in each coordinate divide the frame into nine cells. We cover
the part of the union in each cell by one closed rectangle. Points on a cut
are assigned to the middle row or column, so all four strip hypotheses can
have strict cutoffs.
-/

open MeasureTheory Set

@[expose] public section
noncomputable section
namespace RadoCoveringProblem

private structure CellBound (V : Set (ℝ × ℝ)) (m : ℝ) : Prop where
  compact : IsCompact V
  bound : ar V ≤ m

private theorem cell_bound {a b c d : ℝ} (hx : a ≤ b) (hy : c ≤ d) :
    CellBound (box a b c d) ((b - a) * (d - c)) :=
  ⟨compact_box _ _ _ _, (ar_box hx hy).le⟩

private theorem CellBound.join {V W : Set (ℝ × ℝ)} {m n : ℝ}
    (hV : CellBound V m) (hW : CellBound W n) : CellBound (V ∪ W) (m + n) :=
  ⟨hV.compact.union hW.compact,
    (measureReal_union_le V W).trans (add_le_add hV.bound hW.bound)⟩

private theorem CellBound.deficit_le {V U : Set (ℝ × ℝ)} {m k : ℝ}
    (hV : CellBound V m) (hk : k ≤ 9 - m) (hu : U ⊆ V) : k ≤ 9 - ar U :=
  hk.trans (sub_le_sub_left
    ((measureReal_mono hu hV.compact.measure_lt_top.ne).trans hV.bound) _)

private theorem low_cut {x y : ℝ} (hx : Cap x) (hy : Cap y) : x ≤ 1 - y := by
  linarith only [hx.2, hy.2]

private theorem mid_cut {x y : ℝ} (hx : Cap x) (hy : Cap y) : 1 - x ≤ 2 + y := by
  linarith only [hx.1, hy.1]

private theorem high_cut {x y : ℝ} (hx : Cap x) (hy : Cap y) : 2 + x ≤ 3 - y := by
  linarith only [hx.2, hy.2]

/-- The four directional deficits, with the correction for both pairs of
opposite margins. The corner corrections are four nonnegative squares. -/
theorem deficit {U : Set (ℝ × ℝ)} {l r b t a c e f g h i j : ℝ}
    (hl : Cap l) (hr : Cap r) (hb : Cap b) (ht : Cap t)
    (ha : Cap a) (hc : Cap c) (he : Cap e) (hf : Cap f)
    (hg : Cap g) (hh : Cap h) (hi : Cap i) (hj : Cap j)
    (hu : ∀ p ∈ U, l ≤ p.1 ∧ p.1 ≤ 3-r ∧ b ≤ p.2 ∧ p.2 ≤ 3-t)
    (hB : ∀ p ∈ U, p.2 < 1-t → a ≤ p.1 ∧ p.1 ≤ 3-c)
    (hT : ∀ p ∈ U, 2+b < p.2 → e ≤ p.1 ∧ p.1 ≤ 3-f)
    (hL : ∀ p ∈ U, p.1 < 1-r → g ≤ p.2 ∧ p.2 ≤ 3-h)
    (hR : ∀ p ∈ U, 2+l < p.1 → i ≤ p.2 ∧ p.2 ≤ 3-j) :
    H a c t + H e f b + H g h r + H i j l + 2*(l+r)*(b+t) ≤ 9 - ar U := by
  have bottom := (cell_bound (low_cut ha hr) (low_cut hg ht)).join
    ((cell_bound (mid_cut hr hl) (low_cut hb ht)).join
      (cell_bound (high_cut hl hc) (low_cut hi ht)))
  have middle := (cell_bound (low_cut hl hr) (mid_cut ht hb)).join
    ((cell_bound (mid_cut hr hl) (mid_cut ht hb)).join
      (cell_bound (high_cut hl hr) (mid_cut ht hb)))
  have top := (cell_bound (low_cut he hr) (high_cut hb hh)).join
    ((cell_bound (mid_cut hr hl) (high_cut hb ht)).join
      (cell_bound (high_cut hl hf) (high_cut hb hj)))
  have grid := bottom.join (middle.join top)
  refine grid.deficit_le ?_ ?_
  · unfold H
    linarith only [sq_nonneg (a - g), sq_nonneg (c - i),
      sq_nonneg (e - h), sq_nonneg (f - j)]
  intro p hp
  obtain ⟨xl, xr, yb, yt⟩ := hu p hp
  rcases lt_or_ge p.2 (1 - t) with y | y
  · left
    rcases lt_or_ge p.1 (1 - r) with x | x
    · exact Or.inl ⟨⟨(hB p hp y).1, x.le⟩, ⟨(hL p hp x).1, y.le⟩⟩
    rcases lt_or_ge (2 + l) p.1 with x' | x'
    · exact Or.inr (Or.inr ⟨⟨x'.le, (hB p hp y).2⟩, ⟨(hR p hp x').1, y.le⟩⟩)
    exact Or.inr (Or.inl ⟨⟨x, x'⟩, ⟨yb, y.le⟩⟩)
  right
  rcases lt_or_ge (2 + b) p.2 with y' | y'
  · right
    rcases lt_or_ge p.1 (1 - r) with x | x
    · exact Or.inl ⟨⟨(hT p hp y').1, x.le⟩, ⟨y'.le, (hL p hp x).2⟩⟩
    rcases lt_or_ge (2 + l) p.1 with x' | x'
    · exact Or.inr (Or.inr ⟨⟨x'.le, (hT p hp y').2⟩, ⟨y'.le, (hR p hp x').2⟩⟩)
    exact Or.inr (Or.inl ⟨⟨x, x'⟩, ⟨y'.le, yt⟩⟩)
  left
  rcases lt_or_ge p.1 (1 - r) with x | x
  · exact Or.inl ⟨⟨xl, x.le⟩, ⟨y, y'⟩⟩
  rcases lt_or_ge (2 + l) p.1 with x' | x'
  · exact Or.inr (Or.inr ⟨⟨x'.le, xr⟩, ⟨y, y'⟩⟩)
  exact Or.inr (Or.inl ⟨⟨x, x'⟩, ⟨y, y'⟩⟩)

end RadoCoveringProblem

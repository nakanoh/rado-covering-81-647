module

public import Rado.Measure.Area

/-!
# Overlap of three enlarged squares

Each projected interval contains the unit interval. We keep its two excess
lengths separately. For intersections these lengths are componentwise minima,
so no assumption of equal side lengths or order of the centres is needed.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace RadoCoveringProblem

/-- The square with a border of width one added on every side. -/
def big (S : Square) : Set (ℝ × ℝ) :=
  box (S.x - 1) (S.x + S.side + 1) (S.y - 1) (S.y + S.side + 1)

theorem compact_big (S : Square) : IsCompact (big S) := compact_box _ _ _ _

theorem ar_big (S : Square) : ar (big S) = (S.side + 2)^2 := by
  have hs := S.side_pos
  unfold big
  rw [ar_box (by linarith) (by linarith)]
  ring

namespace Enlargement

private theorem area_add (U V : Set (ℝ × ℝ)) (hU : IsCompact U) (hV : IsCompact V) :
    ar (U ∪ V) + ar (U ∩ V) = ar U + ar V :=
  measureReal_union_add_inter hV.measurableSet hU.measure_lt_top.ne hV.measure_lt_top.ne

private theorem area_three (U V W : Set (ℝ × ℝ)) (hU : IsCompact U) (hV : IsCompact V)
    (hW : IsCompact W) :
    ar (U ∪ V ∪ W) = ar U + ar V + ar W -
      (ar (U ∩ V) + ar (U ∩ W) + ar (V ∩ W) - ar (U ∩ V ∩ W)) := by
  have h := area_add (U ∪ V) W (hU.union hV) hW
  rw [union_inter_distrib_right] at h
  have k := area_add (U ∩ W) (V ∩ W) (hU.inter_right hW.isClosed) (hV.inter_right hW.isClosed)
  have e : U ∩ W ∩ (V ∩ W) = U ∩ V ∩ W := by
    ext x
    simp only [mem_inter_iff]
    exact ⟨fun t => ⟨⟨t.1.1, t.2.1⟩, t.1.2⟩, fun t => ⟨⟨t.1.1, t.2⟩, t.1.2, t.2⟩⟩
  rw [e] at k
  linarith only [h, k, area_add U V hU hV]

/-- The portions of an interval to the left and right of the common unit interval. -/
private structure Wings where
  l : ℝ
  r : ℝ
  hl : 0 ≤ l
  hr : 0 ≤ r

private def excess (a : Wings) : ℝ := a.l + a.r

private def meet (a b : Wings) : Wings :=
  ⟨min a.l b.l, min a.r b.r, le_min a.hl b.hl, le_min a.hr b.hr⟩

private def rect (a b : Wings) := box (1 - a.l) (2 + a.r) (1 - b.l) (2 + b.r)

private theorem rect_area (a b : Wings) : ar (rect a b) = (1 + excess a) * (1 + excess b) := by
  unfold rect excess
  rw [ar_box (by linarith [a.hl, a.hr]) (by linarith [b.hl, b.hr])]
  ring

private theorem rect_inter (a b c d : Wings) :
    rect a b ∩ rect c d = rect (meet a c) (meet b d) := by
  ext z
  simp only [rect, box, mem_inter_iff, mem_prod, mem_Icc, meet]
  have lo (x y t : ℝ) : 1 - min x y ≤ t ↔ 1 - x ≤ t ∧ 1 - y ≤ t := by
    simp only [sub_le_comm (a := 1) (c := t), le_min_iff]
  have hi (x y t : ℝ) : t ≤ 2 + min x y ↔ t ≤ 2 + x ∧ t ≤ 2 + y := by
    rw [← sub_le_iff_le_add', le_min_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  rw [lo, hi, lo, hi]
  tauto

private def pairSum (x y z : ℝ) := min x y + min x z + min y z - min (min x y) z

/-- For each pair at least one member is bounded by the corrected sum. -/
private theorem pairSum_bounds {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x ≤ pairSum x y z ∨ y ≤ pairSum x y z) ∧
    (x ≤ pairSum x y z ∨ z ≤ pairSum x y z) ∧
    (y ≤ pairSum x y z ∨ z ≤ pairSum x y z) := by
  have h₁ : 0 ≤ min x z := le_min hx hz
  have h₂ : 0 ≤ min y z := le_min hy hz
  have h₃ := min_le_left (min x y) z
  have h₄ : min (min x y) z ≤ min x z :=
    le_min (h₃.trans (min_le_left x y)) (min_le_right _ _)
  simp only [← min_le_iff, pairSum]
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem two_sides {L : ℝ} (a b c : Wings) (ha : L ≤ excess a) (hb : L ≤ excess b)
    (hc : L ≤ excess c) :
    L ≤ excess (meet a b) + excess (meet a c) + excess (meet b c) - excess (meet (meet a b) c) := by
  have hl := pairSum_bounds a.hl b.hl c.hl
  have hr := pairSum_bounds a.hr b.hr c.hr
  suffices L ≤ pairSum a.l b.l c.l + pairSum a.r b.r c.r by
    unfold pairSum at this
    simp only [excess, meet]
    linarith only [this]
  unfold excess at ha hb hc
  grind

private theorem excess_nonneg (a : Wings) : 0 ≤ excess a := add_nonneg a.hl a.hr

private theorem excess_meet_le (a b : Wings) : excess (meet a b) ≤ excess a :=
  add_le_add (min_le_left _ _) (min_le_left _ _)

/-- The products of horizontal and vertical excesses in inclusion-exclusion
have nonnegative net contribution. -/
private theorem rect_overlap {L : ℝ} (a b c u v w : Wings)
    (ha : L ≤ excess a) (hb : L ≤ excess b) (hc : L ≤ excess c)
    (hu : L ≤ excess u) (hv : L ≤ excess v) (hw : L ≤ excess w) :
    2 + 2 * L ≤ ar (rect a u ∩ rect b v) + ar (rect a u ∩ rect c w) +
      ar (rect b v ∩ rect c w) - ar (rect a u ∩ rect b v ∩ rect c w) := by
  simp only [rect_inter, rect_area]
  have hm := mul_le_mul (excess_meet_le (meet a b) c) (excess_meet_le (meet u v) w)
    (excess_nonneg _) (excess_nonneg _)
  have hn := mul_nonneg (excess_nonneg (meet a c)) (excess_nonneg (meet u w))
  have hp := mul_nonneg (excess_nonneg (meet b c)) (excess_nonneg (meet v w))
  linarith only [two_sides a b c ha hb hc, two_sides u v w hu hv hw, hm, hn, hp]

private def horizontal (S : Square) (h : Near S) : Wings :=
  ⟨2 - S.x, S.x + S.side - 1, sub_nonneg.mpr h.2.1, sub_nonneg.mpr h.2.2.1⟩

private def vertical (S : Square) (h : Near S) : Wings :=
  ⟨2 - S.y, S.y + S.side - 1, sub_nonneg.mpr h.2.2.2.1, sub_nonneg.mpr h.2.2.2.2⟩

private theorem big_eq (S : Square) (h : Near S) : big S = rect (horizontal S h) (vertical S h) := by
  simp only [big, rect, horizontal, vertical]
  congr 1 <;> ring

private theorem horiz_length (S : Square) (h : Near S) :
    excess (horizontal S h) = 1 + S.side := by
  simp only [excess, horizontal]
  ring

private theorem vert_length (S : Square) (h : Near S) :
    excess (vertical S h) = 1 + S.side := by
  simp only [excess, vertical]
  ring

end Enlargement

open Enlargement

/-- Three enlarged squares through the common unit square save at least
four plus twice the smallest original side in the union bound. -/
theorem enlarged_bound (A B C : Square) (hA : Near A) (hB : Near B) (hC : Near C) :
    ar (big A ∪ big B ∪ big C) ≤ (A.side + 2)^2 + (B.side + 2)^2 + (C.side + 2)^2 -
      4 - 2 * min (min A.side B.side) C.side := by
  let m := min (min A.side B.side) C.side
  have ha : m ≤ A.side := (min_le_left _ _).trans (min_le_left _ _)
  have hb : m ≤ B.side := (min_le_left _ _).trans (min_le_right _ _)
  have hc : m ≤ C.side := min_le_right _ _
  rw [area_three _ _ _ (compact_big A) (compact_big B) (compact_big C), ar_big, ar_big, ar_big,
    big_eq A hA, big_eq B hB, big_eq C hC]
  have h := rect_overlap (L := 1 + m) (horizontal A hA) (horizontal B hB) (horizontal C hC)
    (vertical A hA) (vertical B hB) (vertical C hC)
    (by rw [horiz_length]; linarith) (by rw [horiz_length]; linarith)
    (by rw [horiz_length]; linarith) (by rw [vert_length]; linarith)
    (by rw [vert_length]; linarith) (by rw [vert_length]; linarith)
  unfold m at h
  linarith only [h]

end RadoCoveringProblem

module

public import Rado.Deficit

/-!
# One of the four directions meets the strict criterion

For each axis we group the smaller margin with the two transverse minimum
terms. The two larger margins are paid for together using their product.
-/

@[expose] public section
noncomputable section
namespace RadoCoveringProblem

private def shortfall (x : ℝ) : ℝ := max (3/50 - x) 0
private def penalty (x : ℝ) : ℝ := 3/2 * (shortfall x)^2

private theorem small_margin (x : ℝ) :
    3/2 * (3/50)^2 ≤ penalty x + 2*(9/100)*x := by
  have h : 3/50 - x ≤ shortfall x := le_max_left _ _
  unfold penalty
  linarith only [h, sq_nonneg (shortfall x - 3/50)]

private theorem clipped_margin {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 3/50 - shortfall x ∧ 3/50 - shortfall x ≤ x := by
  unfold shortfall
  refine ⟨sub_nonneg.mpr (max_le (by linarith) (by norm_num)), ?_⟩
  linarith only [le_max_left ((3:ℝ)/50 - x) 0]

private theorem large_margins {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    6/5 * (3/50)^2 ≤ penalty x + penalty y + 2*x*y := by
  obtain ⟨_, ux⟩ := clipped_margin hx
  obtain ⟨vy, uy⟩ := clipped_margin hy
  have hprod := mul_le_mul ux uy vy hx
  unfold penalty
  linarith only [hprod, sq_nonneg (shortfall x - shortfall y),
    sq_nonneg (shortfall x + shortfall y - 4/5 * (3/50))]

private theorem split_penalty (x y : ℝ) :
    penalty (min x y) + penalty (max x y) = penalty x + penalty y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

private theorem margin_cost {l r b t : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    4 * (189/50000) ≤ penalty t + penalty b + penalty r + penalty l +
      2*(9/100)*(min l r + min b t) + 2*(l+r)*(b+t) := by
  have hx : 0 ≤ max l r := hl.trans (le_max_left _ _)
  have hy : 0 ≤ max b t := hb.trans (le_max_left _ _)
  have ux : max l r ≤ l+r := max_le (by linarith) (by linarith)
  have uy : max b t ≤ b+t := max_le (by linarith) (by linarith)
  have hprod := mul_le_mul ux uy hy (add_nonneg hl hr)
  linarith only [hprod, split_penalty l r, split_penalty b t, large_margins hx hy,
    small_margin (min l r), small_margin (min b t)]

/-- A union exceeding the area threshold cannot fail the strict criterion
in all four directions. -/
theorem choose_good {l r b t a c e f g h i j : ℝ}
    (hl : Cap l) (hr : Cap r) (hb : Cap b) (ht : Cap t)
    (hal : l ≤ a) (hcr : r ≤ c) (hel : l ≤ e) (hfr : r ≤ f)
    (hgb : b ≤ g) (hht : t ≤ h) (hib : b ≤ i) (hjt : t ≤ j)
    (hs : H a c t + H e f b + H g h r + H i j l + 2*(l+r)*(b+t) < 9 - D) :
    Good a c t ∨ Good e f b ∨ Good g h r ∨ Good i j l := by
  by_contra bad
  simp only [not_or, Good, not_lt] at bad
  obtain ⟨hB, hT, hL, hR⟩ := bad
  have hcost := margin_cost hl.1 hr.1 hb.1 ht.1
  unfold penalty shortfall at hcost
  unfold D at hs
  linarith only [hs, hcost, hB, hT, hL, hR, min_le_min hal hcr,
    min_le_min hel hfr, min_le_min hgb hht, min_le_min hib hjt]

end RadoCoveringProblem

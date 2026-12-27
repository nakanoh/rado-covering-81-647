module

public import Rado.Basic

/-! # Rational estimates for the three selected squares

The two quadratic certificates below use only exact rational coefficients. In each
certificate, nonnegativity of the product of the distances to the endpoints certifies
that the concave quadratic lies above its chord.
-/

public section
noncomputable section
namespace RadoCoveringProblem

theorem good_small {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha' : a ≤ 17/50) (hc' : c ≤ 17/50) (hd' : d ≤ 17/50) (hg : Good a c d) :
    a+c+d < 3/10 := by
  by_contra! hs
  have hquad : 51/200 ≤ (a+c+d) - (a+c+d)^2/2 := by
    have h : 0 ≤ 17/10 - (a+c+d) := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr hs) h]
  unfold Good H at hg
  rcases le_total d (3/50) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)] at hg
    have hprod : 9/100 * min a c ≤ a*c := by
      rcases le_total a c with hac | hac
      · rw [min_eq_left hac, mul_comm (9/100)]
        exact mul_le_mul_of_nonneg_left (by linarith) ha
      · rw [min_eq_right hac]
        exact mul_le_mul_of_nonneg_right (by linarith) hc
    linarith only [hg, hquad, hprod, sq_nonneg d, mul_nonneg hd (sub_nonneg.mpr h), hd]
  · rw [max_eq_right (sub_nonpos.mpr h)] at hg
    have hprod : 9/100 * min a c - (9/200)^2 ≤ a*c := by
      rcases le_total a c with hac | hac
      · rw [min_eq_left hac]
        linarith only [sq_nonneg (a-9/200), mul_le_mul_of_nonneg_left hac ha]
      · rw [min_eq_right hac]
        linarith only [sq_nonneg (c-9/200), mul_le_mul_of_nonneg_right hac hc]
    linarith only [hg, hquad, hprod, sq_nonneg d]

/-- Lower bound on the surplus after inserting the three side-length estimates.
The last argument is the largest of the first three. -/
private def surplus (a c d t : ℝ) : ℝ :=
  3*D - 21 - (2*D - 6)*(a+c+d) + (D-1)*(a^2+c^2+d^2) - 2*t

private theorem short_sum {a c d : ℝ} (hs : a+c+d ≤ 23/80) :
    0 ≤ surplus a c d a := by
  unfold surplus D
  linarith only [hs, sq_nonneg (a-c-81/566), sq_nonneg (a-d-81/566),
    sq_nonneg (c-d), sq_nonneg (a+c+d-23/80)]

private theorem lateral {a c d : ℝ} (hc : 0 ≤ c) (hac : c ≤ a) (hs₁ : a+c+d ≤ 3/10)
    (hs₂ : a+c+d ≥ 23/80) (hd : 0 ≤ d) (hg : Good a c d) :
    0 ≤ surplus a c d a := by
  unfold Good H at hg
  rw [min_eq_right hac] at hg
  have hw : (max (3/50-d) 0)^2 ≤ (3/50-d)^2 := by
    rcases le_total d (3/50) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
    · rw [max_eq_right (sub_nonpos.mpr h), sq, zero_mul]
      exact sq_nonneg _
  have hprod : 0 ≤ c * (487/500 - 1043/405*a) :=
    mul_nonneg hc (by linarith)
  let s := a+c+d
  have hG : 0 ≤ -14929951/844830*s^2 + 22005904/2112075*s - 225075049/146671875 := by
    have h₁ : 0 ≤ (3/10) - s := sub_nonneg.mpr hs₁
    have h₂ : 0 ≤ s - 23/80 := sub_nonneg.mpr hs₂
    linarith only [h₁, h₂, mul_nonneg h₁ h₂]
  -- The multiplier of the strict directional constraint is 57/5.
  have hsq := sq_nonneg (d + 82053/104300 - 2830/1043*s)
  unfold surplus D
  dsimp [s] at hG hsq
  linarith only [hg, hw, hG, hsq, hprod]

private theorem axial {a c d : ℝ} (had : a ≤ d) (hcd : c ≤ d) (hs₁ : a+c+d ≤ 3/10)
    (hs₂ : a+c+d ≥ 23/80) (hg : Good a c d) :
    0 ≤ surplus a c d d := by
  unfold Good H at hg
  have hw : 3/50 ≤ d := by linarith
  rw [max_eq_right (sub_nonpos.mpr hw)] at hg
  have hmin : min a c ≤ (a+c+d)/3 := by linarith [min_le_left a c, min_le_right a c]
  let s := a+c+d
  have hJ : 0 ≤ -566/243*s^2 + 1967/675*s - 13203311249/23209537500 := by
    have h₁ : 0 ≤ (3/10) - s := sub_nonneg.mpr hs₁
    have h₂ : 0 ≤ s - 23/80 := sub_nonneg.mpr hs₂
    linarith only [h₁, h₂, mul_nonneg h₁ h₂]
  -- The multiplier here is 2 * (D - 1).
  have hsq := sq_nonneg (d - 27/566 - s/3)
  unfold surplus D
  dsimp [s] at hJ hsq
  linarith only [hg, hmin, hJ, hsq]

private theorem either_lateral {a c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hac : c ≤ a)
    (hs : a+c+d < 3/10) (hg : Good a c d) :
    0 ≤ surplus a c d a := by
  rcases le_total (a+c+d) (23/80) with h | h
  · exact short_sum h
  · exact lateral hc hac hs.le h hd hg

private theorem surplus_nonneg {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+c+d < 3/10) (hg : Good a c d) :
    0 ≤ surplus a c d (max (max a c) d) := by
  rcases le_total (max a c) d with h | h
  · rw [max_eq_right h]
    rcases le_total (a+c+d) (23/80) with hs' | hs'
    · have he := short_sum (a := d) (c := c) (d := a) (by linarith)
      unfold surplus D at he ⊢
      linarith only [he]
    · exact axial (max_le_iff.mp h).1 (max_le_iff.mp h).2 hs.le hs' hg
  · rw [max_eq_left h]
    rcases le_total c a with h' | h'
    · rw [max_eq_left h']
      exact either_lateral hc hd h' hs hg
    · rw [max_eq_right h']
      have hgc : Good c a d := by
        unfold Good H at hg ⊢
        rw [add_comm c a, mul_comm c a, min_comm c a]
        exact hg
      have he := either_lateral ha hd h' (by linarith) hgc
      unfold surplus D at he ⊢
      linarith only [he]

private theorem side_mono {a x : ℝ} (ha : a ≤ 3/10) (hx : 1-a ≤ x) :
    D*(1-a)^2 - (1-a+2)^2 ≤ D*x^2 - (x+2)^2 := by
  unfold D
  have h : 0 ≤ (566/81)*(x+1-a)-4 := by linarith
  linarith only [mul_nonneg (sub_nonneg.mpr hx) h]

/-- The expanded union estimate fits inside the available budget. -/
theorem final_ineq {a c d x y z : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+c+d < 3/10) (hg : Good a c d) (hx : 1-a ≤ x) (hy : 1-c ≤ y) (hz : 1-d ≤ z) :
    (x+2)^2+(y+2)^2+(z+2)^2 - 4 - 2*min (min x y) z ≤ D*(x^2+y^2+z^2) := by
  have h := surplus_nonneg ha hc hd hs hg
  have hx' := side_mono (by linarith) hx
  have hy' := side_mono (by linarith) hy
  have hz' := side_mono (by linarith) hz
  have hm : 1 - max (max a c) d ≤ min (min x y) z := by
    have hac := le_max_left (max a c) d
    exact le_min (le_min (by linarith [le_max_left a c]) (by linarith [le_max_right a c]))
      (by linarith [le_max_right (max a c) d])
  unfold surplus at h
  unfold D at h hx' hy' hz' ⊢
  linarith only [h, hx', hy', hz', hm]

end RadoCoveringProblem

module

public import Rado.Geometry
public import Rado.FinalInequality
public import Rado.Penalty

/-! # Extracting three disjoint closed squares -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace RadoCoveringProblem

variable {ι : Type} {F : Finset ι} {S : ι → Square}

/-- The three choices, with the required budget for their unit enlargements. -/
def Triple (F : Finset ι) (S : ι → Square) : Prop :=
  ∃ i ∈ F, ∃ j ∈ F, ∃ k ∈ F,
    Disjoint (S i).toSet (S j).toSet ∧
    Disjoint (S i).toSet (S k).toSet ∧
    Disjoint (S j).toSet (S k).toSet ∧
    ((S i).side+2)^2 + ((S j).side+2)^2 + ((S k).side+2)^2 - 4 -
      2 * min (min (S i).side (S j).side) (S k).side ≤
      D * ((S i).area + (S j).area + (S k).area)

private theorem extract_three {u v : Axis} {a c d : ℝ}
    (hn : ∀ i ∈ F, Near (S i)) (hd : Cap d) (hf : Far F S v d)
    (ha : Edge F S v d u.start a) (hc : Edge F S v d u.back c)
    (hg : Good a c d) : Triple F S := by
  obtain ⟨ha0,ha1⟩ := ha.cap
  obtain ⟨hc0,hc1⟩ := hc.cap
  have hs := good_small ha0 hc0 hd.1 ha1 hc1 hd.2 hg
  obtain ⟨i,hi,hvi,hui⟩ := ha.witness (by linarith [hd.1])
  obtain ⟨j,hj,hvj,huj⟩ := hc.witness (by linarith [hd.1])
  obtain ⟨k,hk,hvk⟩ := hf
  unfold Axis.back at huj hvk
  have xi := (u.bounds (S i) (hn i hi)).2
  have xj := (u.bounds (S j) (hn j hj)).1
  have xk := (v.bounds (S k) (hn k hk)).1
  have ix := (hn i hi).1
  have jx := (hn j hj).1
  have kx := (hn k hk).1
  refine ⟨i, hi, j, hj, k, hk, u.separate ?_, v.separate ?_, v.separate ?_,
    final_ineq (x := (S i).side) (y := (S j).side) (z := (S k).side)
      ha0 hc0 hd.1 hs hg ?_ ?_ ?_⟩
  · linarith only [hui,huj,ix,jx,hs,hd.1]
  · linarith only [hvi,hvk,ix,kx]
  · linarith only [hvj,hvk,jx,kx]
  · linarith only [hui,xi]
  · linarith only [huj,xj]
  · linarith only [hvk,xk]

private theorem margins {l r b t : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hx : l ≤ 3-r) (hy : b ≤ 3-t)
    (h : D < (3-r-l)*(3-t-b)) : Cap l ∧ Cap r ∧ Cap b ∧ Cap t := by
  have hX := h.trans_le (mul_le_mul_of_nonneg_left
    (show 3-t-b ≤ 3 by linarith) (sub_nonneg.mpr hx))
  have hY := h.trans_le (mul_le_mul_of_nonneg_right
    (show 3-r-l ≤ 3 by linarith) (sub_nonneg.mpr hy))
  unfold D at hX hY
  exact ⟨⟨hl, by linarith⟩, ⟨hr, by linarith⟩, ⟨hb, by linarith⟩, ⟨ht, by linarith⟩⟩

private theorem from_margins {l r b t : ℝ} (hn : ∀ i ∈ F, Near (S i))
    (hU : D < ar (covered F S))
    (hl : Cap l) (hr : Cap r) (hb : Cap b) (ht : Cap t)
    (L : ∀ i ∈ F, l ≤ hor.start (S i)) (R : ∀ i ∈ F, r ≤ hor.back (S i))
    (B : ∀ i ∈ F, b ≤ ver.start (S i)) (T : ∀ i ∈ F, t ≤ ver.back (S i))
    (wl : Far F S hor.rev l) (wr : Far F S hor r)
    (wb : Far F S ver.rev b) (wt : Far F S ver t)
    (hbox : ∀ p ∈ covered F S, l ≤ p.1 ∧ p.1 ≤ 3-r ∧ b ≤ p.2 ∧ p.2 ≤ 3-t) :
    Triple F S := by
  obtain ⟨a,al,ha⟩ := edge_exists ver t hor.start hl L
  obtain ⟨c,cr,hc⟩ := edge_exists ver t hor.back hr R
  obtain ⟨e,el,he⟩ := edge_exists ver.rev b hor.start hl L
  obtain ⟨f,fr,hf⟩ := edge_exists ver.rev b hor.back hr R
  obtain ⟨g,gb,hg⟩ := edge_exists hor r ver.start hb B
  obtain ⟨h,ht',hh⟩ := edge_exists hor r ver.back ht T
  obtain ⟨i,ib,hi⟩ := edge_exists hor.rev l ver.start hb B
  obtain ⟨j,jt,hj⟩ := edge_exists hor.rev l ver.back ht T
  have hd := deficit hl hr hb ht ha.cap hc.cap he.cap hf.cap hg.cap hh.cap hi.cap hj.cap
    hbox (edge_points (u := hor) ha hc)
    (fun p hp hp' => edge_points (u := hor) he hf p hp
      (show 3 - p.2 < 1-b by linarith only [hp']))
    (edge_points (u := ver) hg hh)
    (fun p hp hp' => edge_points (u := ver) hi hj p hp
      (show 3 - p.1 < 1-l by linarith only [hp']))
  rcases choose_good hl hr hb ht al cr el fr gb ht' ib jt
    (hd.trans_lt (sub_lt_sub_left hU 9)) with h1|h2|h3|h4
  · exact extract_three (u := hor) hn ht wt ha hc h1
  · exact extract_three (u := hor) hn hb wb he hf h2
  · exact extract_three (u := ver) hn hr wr hg hh h3
  · exact extract_three (u := ver) hn hl wl hi hj h4

theorem four_directions (hne : F.Nonempty) (hn : ∀ i ∈ F, Near (S i))
    (hU : D < ar (covered F S)) : Triple F S := by
  obtain ⟨i,hi,L⟩ := F.exists_min_image (fun k => hor.start (S k)) hne
  obtain ⟨j,hj,R⟩ := F.exists_min_image (fun k => hor.back (S k)) hne
  obtain ⟨m,hm,B⟩ := F.exists_min_image (fun k => ver.start (S k)) hne
  obtain ⟨n,hnt,T⟩ := F.exists_min_image (fun k => ver.back (S k)) hne
  let l := hor.start (S i)
  let r := hor.back (S j)
  let b := ver.start (S m)
  let t := ver.back (S n)
  have hbox : ∀ p ∈ covered F S, l ≤ p.1 ∧ p.1 ≤ 3-r ∧ b ≤ p.2 ∧ p.2 ≤ 3-t := by
    intro p hp
    obtain ⟨k,hk,⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := mem_covered.mp hp
    have xr : r ≤ 3-((S k).x + (S k).side) := R k hk
    have yt : t ≤ 3-((S k).y + (S k).side) := T k hk
    exact ⟨(L k hk).trans hx, by linarith only [xr,hx'], (B k hk).trans hy,
      by linarith only [yt,hy']⟩
  obtain ⟨x,x',y,y'⟩ := hbox _ (mem_covered.mpr ⟨i,hi,(S i).corner⟩)
  have hsub : covered F S ⊆ box l (3-r) b (3-t) := by
    intro p hp
    obtain ⟨a1,a2,a3,a4⟩ := hbox p hp
    exact ⟨⟨a1,a2⟩,a3,a4⟩
  have hle : ar (covered F S) ≤ ar (box l (3-r) b (3-t)) :=
    measureReal_mono hsub (compact_box _ _ _ _).measure_lt_top.ne
  rw [ar_box (x.trans x') (y.trans y')] at hle
  obtain ⟨hl,hr,hb,ht⟩ := margins (hor.nonneg (hn i hi)).1 (hor.nonneg (hn j hj)).2
    (ver.nonneg (hn m hm)).1 (ver.nonneg (hn n hnt)).2
    (x.trans x') (y.trans y') (hU.trans_le hle)
  refine from_margins hn hU hl hr hb ht L R B T ?_ ⟨j,hj,rfl⟩ ?_ ⟨n,hnt,rfl⟩ hbox
  · exact ⟨i,hi,by simp only [Axis.back, Axis.rev]; ring⟩
  · exact ⟨m,hm,by simp only [Axis.back, Axis.rev]; ring⟩

end RadoCoveringProblem

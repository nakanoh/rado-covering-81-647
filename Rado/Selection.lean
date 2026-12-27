module

public import Rado.FourDirections
public import Rado.EnlargedUnion
public import Rado.Normalize

/-! # A local choice and the cost of removing its neighbours -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace RadoCoveringProblem

variable {ι : Type}

def Separated (T : Finset ι) (S : ι → Square) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i).toSet (S j).toSet

open Classical in
def hits (F : Finset ι) (S : ι → Square) (T : Finset ι) : Finset ι :=
  F.filter fun i => ∃ j ∈ T, ¬ Disjoint (S i).toSet (S j).toSet

def Step (F : Finset ι) (S : ι → Square) : Prop :=
  ∃ T ⊆ F, T.Nonempty ∧ Separated T S ∧
    ar (covered (hits F S T) S) ≤ D * ∑ i ∈ T, (S i).area

variable {F T : Finset ι} {S : ι → Square} {i j k : ι}

open Classical in
theorem mem_hits : i ∈ hits F S T ↔ i ∈ F ∧ ∃ j ∈ T, ¬ Disjoint (S i).toSet (S j).toSet :=
  Finset.mem_filter

theorem subset_hits (ht : T ⊆ F) (S : ι → Square) : T ⊆ hits F S T := by
  intro i hi
  exact mem_hits.mpr ⟨ht hi,i,hi,(S i).not_disjoint⟩

theorem Step.unshrink (A : Square) (h : Step F (shrink A ∘ S)) : Step F S := by
  obtain ⟨T,hT,hne,hd,hc⟩ := h
  refine ⟨T,hT,hne,fun i hi j hj hne' => (shrink_disjoint A _ _).mp (hd i hi j hj hne'),?_⟩
  have hh : hits F (shrink A ∘ S) T = hits F S T := by
    ext i
    simp only [mem_hits, Function.comp_apply, shrink_disjoint]
  rw [hh] at hc
  rw [shrink_union A]
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm, Finset.mul_sum]
  simp only [Function.comp_apply, shrink_area]

private theorem meet_big {A B : Square} (hB : B.side ≤ 1)
    (h : ¬ Disjoint B.toSet A.toSet) : B.toSet ⊆ big A := by
  obtain ⟨p, ⟨⟨x1,x2⟩,⟨y1,y2⟩⟩, ⟨⟨u1,u2⟩,⟨v1,v2⟩⟩⟩ := Set.not_disjoint_iff_nonempty_inter.mp h
  rintro q ⟨⟨a,b⟩,⟨c,d⟩⟩
  change (A.x-1 ≤ q.1 ∧ q.1 ≤ A.x+A.side+1) ∧ A.y-1 ≤ q.2 ∧ q.2 ≤ A.y+A.side+1
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem centered_near {A B : Square}
    (hx : A.x = 1) (hy : A.y = 1) (hs : A.side = 1)
    (hB : B.side ≤ 1) (h : ¬ Disjoint B.toSet A.toSet) : Near B := by
  obtain ⟨p, ⟨⟨x1,x2⟩,⟨y1,y2⟩⟩, ⟨⟨u1,u2⟩,⟨v1,v2⟩⟩⟩ := Set.not_disjoint_iff_nonempty_inter.mp h
  exact ⟨hB, by linarith, by linarith, by linarith, by linarith⟩

private theorem index_ne (h : Disjoint (S i).toSet (S j).toSet) : i ≠ j := by
  rintro rfl
  exact (S i).not_disjoint h

private theorem triple_step [DecidableEq ι] (hb : ∀ i ∈ F, (S i).side ≤ 1)
    (hi : i ∈ F) (hj : j ∈ F) (hk : k ∈ F)
    (dij : Disjoint (S i).toSet (S j).toSet) (dik : Disjoint (S i).toSet (S k).toSet)
    (djk : Disjoint (S j).toSet (S k).toSet)
    (h : ar (big (S i) ∪ big (S j) ∪ big (S k)) ≤
        D * ((S i).area + (S j).area + (S k).area)) : Step F S := by
  let T : Finset ι := {i,j,k}
  have ht : T ⊆ F := by
    intro a ha
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  refine ⟨T,ht,⟨i,by simp [T]⟩,?_,?_⟩
  · intro a ha b hb' hne
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha hb'
    rcases ha with rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl <;>
      first | exact (hne rfl).elim | assumption | exact dij.symm | exact dik.symm | exact djk.symm
  · have sub : covered (hits F S T) S ⊆ big (S i) ∪ big (S j) ∪ big (S k) := by
      intro p hp
      obtain ⟨q,hq,hp⟩ := mem_covered.mp hp
      obtain ⟨hq',z,hz,hqz⟩ := mem_hits.mp hq
      have hz' := meet_big (hb q hq') hqz hp
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact Or.inl (Or.inl hz')
      · exact Or.inl (Or.inr hz')
      · exact Or.inr hz'
    have hc := ((compact_big (S i)).union (compact_big (S j))).union (compact_big (S k))
    have hs : ∑ z ∈ T, (S z).area = (S i).area + (S j).area + (S k).area := by
      simp [T, index_ne dij, index_ne dik, index_ne djk, add_assoc]
    rw [hs]
    exact (measureReal_mono sub hc.measure_lt_top.ne).trans h

theorem centered_step (hi : i ∈ F) (hb : ∀ j ∈ F, (S j).side ≤ 1)
    (hu : (S i).x = 1 ∧ (S i).y = 1 ∧ (S i).side = 1) : Step F S := by
  classical
  let G := hits F S {i}
  have hsub : G ⊆ F := fun _ h => (mem_hits.mp h).1
  have hne : G.Nonempty :=
    ⟨i, mem_hits.mpr ⟨hi,i,Finset.mem_singleton_self _,(S i).not_disjoint⟩⟩
  by_cases hsmall : ar (covered G S) ≤ D
  · refine ⟨{i},Finset.singleton_subset_iff.mpr hi,Finset.singleton_nonempty _,?_,?_⟩
    · simp [Separated]
    · simpa only [Finset.sum_singleton, Square.area, hu.2.2, one_pow, mul_one] using hsmall
  have hn : ∀ j ∈ G, Near (S j) := by
    intro j hj
    obtain ⟨hj',k,hk,h⟩ := mem_hits.mp hj
    obtain rfl := Finset.mem_singleton.mp hk
    exact centered_near hu.1 hu.2.1 hu.2.2 (hb j hj') h
  obtain ⟨a,ha,b,hb',c,hc,dab,dac,dbc,budget⟩ := four_directions hne hn (lt_of_not_ge hsmall)
  exact triple_step hb (hsub ha) (hsub hb') (hsub hc) dab dac dbc
    ((enlarged_bound _ _ _ (hn a ha) (hn b hb') (hn c hc)).trans budget)

theorem selection_step (hne : F.Nonempty) (S : ι → Square) : Step F S := by
  obtain ⟨i,hi,hmax⟩ := F.exists_max_image (fun j => (S j).side) hne
  exact Step.unshrink (S i) (centered_step (S := shrink (S i) ∘ S)
    hi (fun j hj => shrink_le _ _ (hmax j hj)) (shrink_unit _))

end RadoCoveringProblem

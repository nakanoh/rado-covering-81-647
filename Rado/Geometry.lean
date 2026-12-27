module

public import Rado.Measure.Area

/-! # Coordinates, finite extrema and strict separation -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace RadoCoveringProblem

variable {ι : Type}

def covered (F : Finset ι) (S : ι → Square) := ⋃ i ∈ F, (S i).toSet

theorem mem_covered {F : Finset ι} {S : ι → Square} {p : ℝ × ℝ} :
    p ∈ covered F S ↔ ∃ i ∈ F, p ∈ (S i).toSet := by
  simp [covered]

theorem compact_covered (F : Finset ι) (S : ι → Square) : IsCompact (covered F S) :=
  F.isCompact_biUnion fun _ _ => isCompact_Icc.prod isCompact_Icc

theorem Square.corner (A : Square) : (A.x, A.y) ∈ A.toSet :=
  ⟨⟨le_rfl, le_add_of_nonneg_right A.side_pos.le⟩,
   ⟨le_rfl, le_add_of_nonneg_right A.side_pos.le⟩⟩

theorem Square.not_disjoint (A : Square) : ¬ Disjoint A.toSet A.toSet :=
  fun h => Set.disjoint_left.mp h A.corner A.corner

/-- One coordinate, with either orientation of its axis. -/
structure Axis where
  coord : ℝ × ℝ → ℝ
  start : Square → ℝ
  mem : ∀ A : Square, ∀ p ∈ A.toSet, start A ≤ coord p ∧ coord p ≤ start A + A.side
  bounds : ∀ A : Square, Near A → start A ≤ 2 ∧ 1 ≤ start A + A.side

def hor : Axis :=
  ⟨Prod.fst, Square.x, fun _ _ hp => hp.1, fun _ h => ⟨h.2.1, h.2.2.1⟩⟩

def ver : Axis :=
  ⟨Prod.snd, Square.y, fun _ _ hp => hp.2, fun _ h => h.2.2.2⟩

def Axis.back (u : Axis) (A : Square) : ℝ := 3 - (u.start A + A.side)

def Axis.rev (u : Axis) : Axis where
  coord p := 3 - u.coord p
  start := u.back
  mem A p hp := by
    obtain ⟨a,b⟩ := u.mem A p hp
    unfold back
    constructor <;> linarith
  bounds A h := by
    obtain ⟨a,b⟩ := u.bounds A h
    unfold back
    constructor <;> linarith

theorem Axis.nonneg (u : Axis) {A : Square} (h : Near A) :
    0 ≤ u.start A ∧ 0 ≤ u.back A := by
  obtain ⟨a,b⟩ := u.bounds A h
  unfold back
  constructor <;> linarith [h.1]

theorem Axis.separate (u : Axis) {A B : Square} (h : u.start A + A.side < u.start B) :
    Disjoint A.toSet B.toSet := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  exact h.not_ge ((u.mem B p hq).1.trans (u.mem A p hp).2)

/-- A clipped minimum, witnessed unless the cap is attained. -/
structure Edge (F : Finset ι) (S : ι → Square) (v : Axis) (d : ℝ)
    (f : Square → ℝ) (a : ℝ) : Prop where
  cap : Cap a
  lower : ∀ i ∈ F, v.start (S i) < 1-d → a ≤ f (S i)
  witness : a < 17/50 → ∃ i ∈ F, v.start (S i) < 1-d ∧ f (S i) = a

variable {F : Finset ι} {S : ι → Square}

theorem edge_exists (v : Axis) (d : ℝ) (f : Square → ℝ) {l : ℝ} (hl : Cap l)
    (hf : ∀ i ∈ F, l ≤ f (S i)) :
    ∃ a, l ≤ a ∧ Edge F S v d f a := by
  classical
  let G := F.filter fun i => v.start (S i) < 1-d
  by_cases he : G.Nonempty
  · obtain ⟨k,hk,hmin⟩ := G.exists_min_image (fun i => f (S i)) he
    obtain ⟨hkF,hkv⟩ := Finset.mem_filter.mp hk
    have hlo := le_min (hf k hkF) hl.2
    refine ⟨min (f (S k)) (17/50), hlo, ⟨hl.1.trans hlo, min_le_right _ _⟩, ?_, ?_⟩
    · exact fun i hi hv => (min_le_left _ _).trans (hmin i (Finset.mem_filter.mpr ⟨hi,hv⟩))
    · intro h
      refine ⟨k,hkF,hkv, (min_eq_left ?_).symm⟩
      exact le_of_not_gt fun h' => h.not_ge (le_min h'.le le_rfl)
  · refine ⟨17/50, hl.2, ⟨by norm_num, le_rfl⟩, ?_, fun h => (lt_irrefl _ h).elim⟩
    exact fun i hi hv => (he ⟨i, Finset.mem_filter.mpr ⟨hi,hv⟩⟩).elim

def Far (F : Finset ι) (S : ι → Square) (v : Axis) (d : ℝ) : Prop :=
  ∃ i ∈ F, v.back (S i) = d

theorem edge_points {u v : Axis} {d a c : ℝ}
    (ha : Edge F S v d u.start a) (hc : Edge F S v d u.back c)
    (p : ℝ × ℝ) (hp : p ∈ covered F S) (h : v.coord p < 1-d) :
    a ≤ u.coord p ∧ u.coord p ≤ 3-c := by
  obtain ⟨i,hi,hp⟩ := mem_covered.mp hp
  have hv := (v.mem (S i) p hp).1.trans_lt h
  have h1 := ha.lower i hi hv
  have h2 := hc.lower i hi hv
  unfold Axis.back at h2
  obtain ⟨hu,hu'⟩ := u.mem (S i) p hp
  exact ⟨h1.trans hu, by linarith⟩

end RadoCoveringProblem

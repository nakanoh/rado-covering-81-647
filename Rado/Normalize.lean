module

public import Rado.Geometry

/-! # Moving the largest square to the central unit square -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace RadoCoveringProblem

variable {ι : Type}

def offset (A : Square) : ℝ × ℝ := (A.x - A.side, A.y - A.side)

def shrink (A B : Square) : Square where
  x := (B.x - (offset A).1) / A.side
  y := (B.y - (offset A).2) / A.side
  side := B.side / A.side
  side_pos := div_pos B.side_pos A.side_pos

def grow (A : Square) (p : ℝ × ℝ) : ℝ × ℝ := offset A + A.side • p

theorem grow_surjective (A : Square) : Function.Surjective (grow A) := by
  intro p
  refine ⟨A.side⁻¹ • (p - offset A), ?_⟩
  rw [grow, smul_inv_smul₀ A.side_pos.ne', add_comm, sub_add_cancel]

private theorem coord_mem {x y o s t : ℝ} (hs : 0 < s) :
    y ∈ Icc ((x-o)/s) ((x-o)/s + t/s) ↔ o + s*y ∈ Icc x (x+t) := by
  rw [Set.mem_Icc, Set.mem_Icc, ← add_div, div_le_iff₀ hs, le_div_iff₀ hs, mul_comm y s]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem shrink_mem (A B : Square) (p : ℝ × ℝ) :
    p ∈ (shrink A B).toSet ↔ grow A p ∈ B.toSet :=
  and_congr (coord_mem A.side_pos) (coord_mem A.side_pos)

theorem shrink_disjoint (A B C : Square) :
    Disjoint (shrink A B).toSet (shrink A C).toSet ↔ Disjoint B.toSet C.toSet := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h p hp hq
    obtain ⟨q,rfl⟩ := grow_surjective A p
    exact h ((shrink_mem A B q).mpr hp) ((shrink_mem A C q).mpr hq)
  · exact fun h p hp hq => h ((shrink_mem A B p).mp hp) ((shrink_mem A C p).mp hq)

theorem shrink_area (A B : Square) :
    A.side^2 * (shrink A B).area = B.area := by
  change A.side^2 * (B.side / A.side)^2 = B.side^2
  rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ A.side_pos.ne')]

theorem shrink_union (A : Square) (F : Finset ι) (S : ι → Square) :
    ar (covered F S) = A.side^2 * ar (covered F (shrink A ∘ S)) := by
  have him : covered F S = grow A '' covered F (shrink A ∘ S) := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,rfl⟩ := grow_surjective A p
      obtain ⟨i,hi,hi'⟩ := mem_covered.mp hp
      exact ⟨q, mem_covered.mpr ⟨i,hi,(shrink_mem A (S i) q).mpr hi'⟩, rfl⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨i,hi,hi'⟩ := mem_covered.mp hq
      exact mem_covered.mpr ⟨i,hi,(shrink_mem A (S i) q).mp hi'⟩
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [him, show grow A = (fun p => offset A + p) ∘ (fun p : ℝ × ℝ => A.side • p) from rfl,
    Set.image_comp, Set.image_smul, ar, Measure.real, image_add_left,
    Measure.volume_eq_prod, measure_preimage_add,
    Measure.addHaar_smul, hdim, abs_of_nonneg (sq_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

theorem shrink_unit (A : Square) :
    (shrink A A).x = 1 ∧ (shrink A A).y = 1 ∧ (shrink A A).side = 1 := by
  simp [shrink, offset, div_self A.side_pos.ne']

theorem shrink_le (A B : Square) (h : B.side ≤ A.side) : (shrink A B).side ≤ 1 :=
  (div_le_one A.side_pos).mpr h

end RadoCoveringProblem

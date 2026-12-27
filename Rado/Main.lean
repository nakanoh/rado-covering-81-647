module

public import Rado.Selection

/-! # Finite removal induction and the consequence for Radó's constant -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace RadoCoveringProblem

variable {ι : Type}

private theorem merge {F T V : Finset ι} {S : ι → Square} [DecidableEq ι]
    (hT : T ⊆ F) (hV : V ⊆ F \ hits F S T)
    (ht : Separated T S) (hv : Separated V S) :
    Disjoint T V ∧ Separated (T ∪ V) S := by
  have cross : ∀ i ∈ V, ∀ j ∈ T, Disjoint (S i).toSet (S j).toSet := by
    intro i hi j hj
    obtain ⟨hiF,hn⟩ := Finset.mem_sdiff.mp (hV hi)
    exact of_not_not fun h => hn (mem_hits.mpr ⟨hiF,j,hj,h⟩)
  constructor
  · exact Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_sdiff.mp (hV hj)).2 (subset_hits hT S hi)
  · intro i hi j hj hne
    rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
    · exact ht i hi j hj hne
    · exact (cross j hj i hi).symm
    · exact cross i hi j hj
    · exact hv i hi j hj hne

private theorem area_split (F G : Finset ι) (S : ι → Square) [DecidableEq ι] :
    ar (covered F S) ≤ ar (covered G S) + ar (covered (F \ G) S) := by
  have sub : covered F S ⊆ covered G S ∪ covered (F \ G) S := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_covered.mp hp
    by_cases hi' : i ∈ G
    · exact Or.inl (mem_covered.mpr ⟨i,hi',hp⟩)
    · exact Or.inr (mem_covered.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,hi'⟩,hp⟩)
  have hc := (compact_covered G S).union (compact_covered (F \ G) S)
  exact (measureReal_mono sub hc.measure_lt_top.ne).trans (measureReal_union_le _ _)

/-- At every step all squares touching a chosen square are removed. -/
theorem covering_budget (F : Finset ι) (S : ι → Square) :
    ∃ T ⊆ F, Separated T S ∧ ar (covered F S) ≤ D * ∑ i ∈ T, (S i).area := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅, Finset.Subset.refl _, by simp [Separated], by simp [covered,ar,Measure.real]⟩
    obtain ⟨T,hT,⟨i,hi⟩,ht,hc⟩ := selection_step hne S
    have hlt : F \ hits F S T ⊂ F := by
      refine ⟨Finset.sdiff_subset, fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h (hT hi))).2 (subset_hits hT S hi)
    obtain ⟨V,hV,hv,ha⟩ := ih _ hlt
    obtain ⟨hd,hs⟩ := merge hT hV ht hv
    refine ⟨T ∪ V, Finset.union_subset hT (hV.trans Finset.sdiff_subset), hs, ?_⟩
    rw [Finset.sum_union hd, mul_add]
    exact (area_split F (hits F S T) S).trans (add_le_add hc ha)

/-- The closed squares in the returned subfamily are disjoint even at their boundaries. -/
theorem rado_covering_closed (F : Finset ι) (S : ι → Square) :
    ∃ T ⊆ F, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i).toSet (S j).toSet) ∧
      81 / 647 * (unionArea F S).toReal ≤ ∑ i ∈ T, (S i).area := by
  obtain ⟨T,hT,hd,h⟩ := covering_budget F S
  refine ⟨T,hT,hd,?_⟩
  change (81:ℝ) / 647 * ar (covered F S) ≤ _
  unfold D at h
  linarith only [h]

/-- The same budget directly in the extended nonnegative reals. -/
theorem unionArea_budget (F : Finset ι) (S : ι → Square) :
    ∃ T ⊆ F, Separated T S ∧ unionArea F S ≤ ENNReal.ofReal (D * ∑ i ∈ T, (S i).area) := by
  obtain ⟨T,hT,hd,h⟩ := covering_budget F S
  refine ⟨T,hT,hd,?_⟩
  have hfin : unionArea F S ≠ ⊤ := (compact_covered F S).measure_lt_top.ne
  change (unionArea F S).toReal ≤ _ at h
  exact (ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal h)

theorem maxDisjointArea_lower (F : Finset ι) (S : ι → Square) :
    81 / 647 * (unionArea F S).toReal ≤ maxDisjointArea F S := by
  obtain ⟨T,hT,hd,h⟩ := rado_covering_closed F S
  refine h.trans (le_csSup ?_ ?_)
  · refine ⟨∑ i ∈ F, (S i).area, ?_⟩
    rintro a ⟨W,hW,_,rfl⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hW fun _ _ _ => sq_nonneg _
  · refine ⟨T,hT,?_,rfl⟩
    intro i hi j hj hne
    rw [Square.InteriorDisjoint, Set.disjoint_iff_inter_eq_empty.mp (hd i hi j hj hne),
      measure_empty]

private theorem ratios_nonempty : radoRatios.Nonempty := by
  let A : Square := ⟨0,0,1,one_pos⟩
  refine ⟨_,Unit,{()},fun _ => A,?_,rfl⟩
  simp only [unionArea, Finset.mem_singleton, Set.iUnion_const]
  rw [A.volume_toSet, show A.area = 1 from one_pow _, ENNReal.ofReal_one]

/-- Lower bound for the infimum in the Formal Conjectures statement. -/
theorem rado_covering_problem_lower_bound : 81 / 647 ≤ radoConstant := by
  apply le_csInf ratios_nonempty
  rintro r ⟨ι,F,S,hF,rfl⟩
  simpa only [hF, ENNReal.toReal_one, mul_one] using maxDisjointArea_lower F S

theorem relative_improvement : (81:ℝ) / 647 = (1/8) * (1 + 1/647) := by norm_num

end RadoCoveringProblem

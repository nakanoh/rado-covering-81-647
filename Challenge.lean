module

public import Rado.Basic

/-! Statements for independent comparison. -/
@[expose] public section

namespace RadoCoveringProblem

namespace Palomar

variable {ι : Type}

theorem rado_covering_closed (F : Finset ι) (S : ι → Square) :
    ∃ T ⊆ F, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i).toSet (S j).toSet) ∧
      81 / 647 * (unionArea F S).toReal ≤ ∑ i ∈ T, (S i).area := by
  sorry

theorem maxDisjointArea_lower (F : Finset ι) (S : ι → Square) :
    81 / 647 * (unionArea F S).toReal ≤ maxDisjointArea F S := by
  sorry

theorem rado_covering_problem_lower_bound : 81 / 647 ≤ radoConstant := by
  sorry

theorem relative_improvement : (81:ℝ) / 647 = (1/8) * (1 + 1/647) := by
  sorry

end Palomar
end RadoCoveringProblem

module

public import Rado.Main

/-! Proofs of the comparison statements from the verified library. -/
@[expose] public section

namespace RadoCoveringProblem

namespace Palomar

variable {ι : Type}

theorem rado_covering_closed (F : Finset ι) (S : ι → Square) :
    ∃ T ⊆ F, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i).toSet (S j).toSet) ∧
      81 / 647 * (unionArea F S).toReal ≤ ∑ i ∈ T, (S i).area := by
  exact RadoCoveringProblem.rado_covering_closed F S

theorem maxDisjointArea_lower (F : Finset ι) (S : ι → Square) :
    81 / 647 * (unionArea F S).toReal ≤ maxDisjointArea F S := by
  exact RadoCoveringProblem.maxDisjointArea_lower F S

theorem rado_covering_problem_lower_bound : 81 / 647 ≤ radoConstant := by
  exact RadoCoveringProblem.rado_covering_problem_lower_bound

theorem relative_improvement : (81:ℝ) / 647 = (1/8) * (1 + 1/647) := by
  exact RadoCoveringProblem.relative_improvement

end Palomar
end RadoCoveringProblem

module

public import Rado.Basic
public import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace RadoCoveringProblem

def box (a b c d : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
def ar (U : Set (ℝ × ℝ)) : ℝ := volume.real U

theorem compact_box (a b c d : ℝ) : IsCompact (box a b c d) :=
  isCompact_Icc.prod isCompact_Icc

theorem ar_box {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ar (box a b c d) = (b-a)*(d-c) := by
  rw [ar, Measure.real, box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

end RadoCoveringProblem

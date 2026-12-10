import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

private def cyclePatrolPosition (n : ℕ) (steps : ℕ → Bool) : ℕ → ZMod (n + 3)
  | 0 => 0
  | t + 1 => if steps t then cyclePatrolPosition n steps t + 1 else cyclePatrolPosition n steps t - 1

private def cyclePatrolCovers (n : ℕ) (steps : ℕ → Bool) (t : ℕ) : Prop :=
  ∀ v, ∃ j ≤ t, cyclePatrolPosition n steps j = v

private abbrev CyclePatrolPath := ℕ → Bool
private abbrev CyclePatrolSchedule := ℕ → unitInterval

private noncomputable def cyclePatrolLaw (p : CyclePatrolSchedule) : Measure CyclePatrolPath :=
  Measure.infinitePi (fun t => bernoulliMeasure true false (p t))

private noncomputable def cyclePatrolCoverTime (n : ℕ) (ω : CyclePatrolPath) : ℝ≥0∞ :=
  letI := Classical.dec
  ⨅ t : ℕ, if cyclePatrolCovers n ω t then (t : ℝ≥0∞) else ⊤

private noncomputable def cyclePatrolExpected (n : ℕ) (p : CyclePatrolSchedule) : ℝ≥0∞ :=
  ∫⁻ ω, cyclePatrolCoverTime n ω ∂cyclePatrolLaw p

private def cyclePatrolAdmissible (p : CyclePatrolSchedule) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ (p t : ℝ) ∧ (p t : ℝ) ≤ 1 - c

/-- The parameter n gives a cycle with n + 3 vertices. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (∀ p : CyclePatrolSchedule, cyclePatrolAdmissible p →
      cyclePatrolExpected n p < ⊤ ∧ (↑(n + 2) : ℝ≥0∞) < cyclePatrolExpected n p) ∧
    IsGLB {e : ℝ≥0∞ | ∃ p : CyclePatrolSchedule, cyclePatrolAdmissible p ∧ cyclePatrolExpected n p = e}
      (↑(n + 2) : ℝ≥0∞)

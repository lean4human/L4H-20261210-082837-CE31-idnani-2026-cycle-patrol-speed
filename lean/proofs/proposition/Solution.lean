-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum

open scoped ENNReal unitInterval
open D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum

open private cyclePatrolAdmissible from wishpool_target_prop
open private cyclePatrolExpected from wishpool_target_prop
open private cyclePatrolLaw from cyclePatrolExpected
open private cyclePatrolCoverTime from cyclePatrolExpected
open private cyclePatrolCovers from cyclePatrolCoverTime
open private cyclePatrolPosition from cyclePatrolCovers
open private D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.Covers from
  D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.coverTime
open private D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.position from Covers

theorem wishpool_solution : wishpool_target_prop := by
  have hPosition (n : ℕ) (ω : ℕ → Bool) (t : ℕ) :
      cyclePatrolPosition n ω t = position n ω t := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [cyclePatrolPosition, position, ih]
  have hCovers (n : ℕ) (ω : ℕ → Bool) (t : ℕ) :
      cyclePatrolCovers n ω t ↔ Covers n ω t := by
    simp only [cyclePatrolCovers, Covers, hPosition]
  have hCoverTime (n : ℕ) (ω : ℕ → Bool) :
      cyclePatrolCoverTime n ω = coverTime n ω := by
    classical
    unfold cyclePatrolCoverTime coverTime
    apply congrArg (fun f : ℕ → ℝ≥0∞ => ⨅ t : ℕ, f t)
    funext t
    by_cases ht : Covers n ω t
    · have ht' := (hCovers n ω t).mpr ht
      simp only [if_pos ht', if_pos ht]
    · have ht' : ¬ cyclePatrolCovers n ω t := fun h => ht ((hCovers n ω t).mp h)
      simp only [if_neg ht', if_neg ht]
  have hExpected (n : ℕ) (p : Schedule) :
      cyclePatrolExpected n p = expected n p := by
    simp only [cyclePatrolExpected, expected, cyclePatrolLaw, law, hCoverTime]
  unfold wishpool_target_prop
  intro n
  simpa only [cyclePatrolAdmissible, Admissible, hExpected] using
    D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.result n

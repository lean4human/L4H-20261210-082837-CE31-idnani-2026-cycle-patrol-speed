-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum

open scoped ENNReal unitInterval
open D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum

open private cyclePatrolAdmissible from Target
open private cyclePatrolExpected from Target
open private cyclePatrolLaw from Target
open private cyclePatrolCoverTime from Target
open private cyclePatrolCovers from Target
open private cyclePatrolPosition from Target
open private D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.Covers from
  D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum
open private D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.position from
  D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum

theorem wishpool_solution : wishpool_target_prop := by
  have hPosition (n : ℕ) (ω : ℕ → Bool) (t : ℕ) :
      cyclePatrolPosition n ω t =
        D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.position n ω t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [cyclePatrolPosition,
        D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.position, ih]
  have hCovers (n : ℕ) (ω : ℕ → Bool) (t : ℕ) :
      cyclePatrolCovers n ω t ↔
        D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.Covers n ω t := by
    simp only [cyclePatrolCovers,
      D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.Covers, hPosition]
  have hCoverTime (n : ℕ) (ω : ℕ → Bool) :
      cyclePatrolCoverTime n ω = coverTime n ω := by
    classical
    unfold cyclePatrolCoverTime coverTime
    apply congrArg (fun f : ℕ → ℝ≥0∞ => ⨅ t : ℕ, f t)
    funext t
    by_cases ht : D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.Covers n ω t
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

import LG.Simulation
import LG.Learning
import LG.Discovery

/-! # Comparison contract
Resource counters are abstract measured quantities. No frontier model is
instantiated, and no experimental results are assumed. Dense pair count
is a proxy for a single dense attention operation, not total Transformer cost. -/
namespace LG

def densePairs (tokens : Nat) : Nat := tokens * tokens

theorem local_visits_vs_dense_pairs (g : Graph V A) (a : A) (D tokens : Nat)
    (frontier : List V) (hdegree : ∀ v, (g.out a v).length ≤ D)
    (hbudget : frontier.length * D ≤ densePairs tokens) :
    edgeVisits g a frontier ≤ densePairs tokens :=
  Nat.le_trans (visits_le g a D hdegree frontier) hbudget

structure Measurements where
  correct : Nat
  trainingExamples : Nat
  trainingWork : Nat
  inferenceWork : Nat
  peakBits : Nat

/-- Meaningful only for matched task suites, scoring, and work units. -/
def Competitive (graph baseline : Measurements) : Prop :=
  baseline.correct ≤ graph.correct ∧
  graph.trainingExamples ≤ baseline.trainingExamples ∧
  graph.trainingWork ≤ baseline.trainingWork ∧
  graph.inferenceWork ≤ baseline.inferenceWork ∧
  graph.peakBits ≤ baseline.peakBits

/-- This predicate is an open research target, not an asserted axiom.
An evaluator must account for encoding, graph storage, learning,
planning, decoding and tool use in addition to local edge enumeration. -/
def FrontierParity (baseline : Measurements) (evaluate : Candidate → Measurements) : Prop :=
  ∃ c, Competitive (evaluate c) baseline

def score [DecidableEq O] (predict : T → O) : List (T × O) → Nat
  | [] => 0
  | (x, expected) :: rest =>
    (if predict x = expected then 1 else 0) + score predict rest

theorem same_behavior_same_score [DecidableEq O] (f g : T → O)
    (h : ∀ x, f x = g x) (suite : List (T × O)) :
    score f suite = score g suite := by
  induction suite with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨x, y⟩
    simp [score, h x, ih]

/-- The comparison relation is transitive, provided the same evaluation
protocol was used for all measurements. -/
theorem competitive_trans {a b c : Measurements}
    (hab : Competitive a b) (hbc : Competitive b c) : Competitive a c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hab
  obtain ⟨k1, k2, k3, k4, k5⟩ := hbc
  exact ⟨Nat.le_trans k1 h1, Nat.le_trans h2 k2, Nat.le_trans h3 k3,
    Nat.le_trans h4 k4, Nat.le_trans h5 k5⟩

end LG

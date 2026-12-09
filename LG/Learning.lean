import LG.Latent

/-! # Local learning and transfer
The deterministic observation model assumes stationary, consistent feedback.
Replacing a row is not a guarantee of retention after contradictory evidence.
Transfer is proved only under an explicit shared-transition factorization. -/
namespace LG

def observe [DecidableEq V] [DecidableEq A] (g : Graph V A)
    (a : A) (src dst : V) : Graph V A where
  out b u := if b = a ∧ u = src then [dst] else g.out b u

theorem observed_row [DecidableEq V] [DecidableEq A]
    (g : Graph V A) (a : A) (src dst : V) :
    (observe g a src dst).out a src = [dst] := by
  simp [observe]

theorem other_row_preserved [DecidableEq V] [DecidableEq A]
    (g : Graph V A) (a b : A) (src dst u : V)
    (h : ¬ (b = a ∧ u = src)) :
    (observe g a src dst).out b u = g.out b u := by
  simp [observe, h]

theorem observation_recovers [DecidableEq V] [DecidableEq A]
    (g : Graph V A) (a : A) (src dst : V) :
    propagate (observe g a src dst) a (fun v => v = src) =
      (fun v => v = dst) := by
  funext v
  apply propext
  constructor
  · rintro ⟨u, hu, he⟩
    subst u
    simpa [observed_row] using he
  · intro h
    subst v
    exact ⟨src, rfl, by simp [observed_row]⟩

theorem two_observations_retained [DecidableEq V] [DecidableEq A]
    (g : Graph V A) (a b : A) (src dst u w : V)
    (h : ¬ (a = b ∧ src = u)) :
    (observe (observe g a src dst) b u w).out a src = [dst] := by
  rw [other_row_preserved _ b a u w src h, observed_row]

universe w

/-- A context-invariant skill uses one graph for all contexts.
The contexts are not duplicated in the stored skill model. -/
def liftContext (g : Graph V A) (C : Type w) : Graph (C × V) A where
  out a v := (g.out a v.2).map (fun dst => (v.1, dst))

theorem one_shot_transfer [DecidableEq V] [DecidableEq A]
    (g : Graph V A) (C : Type w) (a : A) (src dst : V) (c : C) :
    (liftContext (observe g a src dst) C).out a (c, src) = [(c, dst)] := by
  simp [liftContext, observed_row]

/-- Without structural assumptions, two worlds can agree on all observed
rows and disagree on an unobserved one. -/
def ambiguousWorld (hidden : Bool) : Graph Bool Unit where
  out _ src := if src then [hidden] else [false]

theorem indistinguishable_observation :
    (ambiguousWorld false).out () false = (ambiguousWorld true).out () false := rfl

theorem unseen_row_ambiguous :
    (ambiguousWorld false).out () true ≠ (ambiguousWorld true).out () true := by
  decide

theorem no_guaranteed_unseen_prediction (prediction : Bool) :
    ∃ hidden : Bool, prediction ∉ (ambiguousWorld hidden).out () true := by
  cases prediction
  · exact ⟨true, by decide⟩
  · exact ⟨false, by decide⟩

end LG

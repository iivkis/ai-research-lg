import LG.Latent

/-! # Constructive discovery
Finite candidate search is sound and complete relative to a supplied checker
and hypothesis space. This is not a proof of scientific novelty or efficient
open-ended discovery. A path is a composition of graph actions. -/
namespace LG

def search (ok : C → Bool) : List C → Option C
  | [] => none
  | x :: xs => if ok x then some x else search ok xs

theorem search_sound (ok : C → Bool) (xs : List C) (c : C)
    (h : search ok xs = some c) : c ∈ xs ∧ ok c = true := by
  induction xs with
  | nil => simp [search] at h
  | cons x rest ih =>
    by_cases hx : ok x = true
    · have h' : some x = some c := by simpa [search, hx] using h
      have he := Option.some.inj h'
      subst c
      exact ⟨by simp, hx⟩
    · have h' : search ok rest = some c := by simpa [search, hx] using h
      obtain ⟨hm, hk⟩ := ih h'
      exact ⟨by simp [hm], hk⟩

theorem search_complete (ok : C → Bool) (xs : List C)
    (h : ∃ c ∈ xs, ok c = true) : ∃ c, search ok xs = some c := by
  induction xs with
  | nil => simp at h
  | cons x rest ih =>
    by_cases hx : ok x = true
    · exact ⟨x, by simp [search, hx]⟩
    · obtain ⟨c, hc, hk⟩ := h
      rcases List.mem_cons.mp hc with he | hm
      · subst c
        exact False.elim (hx hk)
      · obtain ⟨y, hy⟩ := ih ⟨c, hm, hk⟩
        exact ⟨y, by simpa [search, hx] using hy⟩

def sequences (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap (fun a => (sequences alphabet n).map (List.cons a))

theorem sequences_complete (alphabet : List A) (n : Nat) (xs : List A)
    (hlen : xs.length = n) (h : ∀ a ∈ xs, a ∈ alphabet) :
    xs ∈ sequences alphabet n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sequences]
    | cons a rest => simp at hlen
  | succ n ih =>
    cases xs with
    | nil => simp at hlen
    | cons a rest =>
      have ha : a ∈ alphabet := h a (by simp)
      have hr : ∀ b ∈ rest, b ∈ alphabet := by
        intro b hb
        exact h b (by simp [hb])
      have hl : rest.length = n := by simpa using hlen
      have hm := ih rest hl hr
      rw [sequences, List.mem_flatMap]
      exact ⟨a, ha, List.mem_map.mpr ⟨rest, hm, rfl⟩⟩

def accepts [DecidableEq V] (g : Graph V A) (start goal : V) (as : List A) : Bool :=
  decide (goal ∈ runFrontier g [start] as)

def discover [DecidableEq V] (g : Graph V A) (alphabet : List A)
    (start goal : V) (n : Nat) : Option (List A) :=
  search (accepts g start goal) (sequences alphabet n)

theorem discover_sound [DecidableEq V] (g : Graph V A) (alphabet : List A)
    (start goal : V) (n : Nat) (as : List A)
    (h : discover g alphabet start goal n = some as) :
    run g (fun v => v ∈ [start]) as goal := by
  have hs := (search_sound (accepts g start goal) (sequences alphabet n) as h).2
  have hm : goal ∈ runFrontier g [start] as := by
    simpa [accepts] using hs
  rw [← frontier_refines g [start] as]
  exact hm

theorem discover_complete [DecidableEq V] (g : Graph V A) (alphabet : List A)
    (start goal : V) (n : Nat) (as : List A)
    (hlen : as.length = n) (ha : ∀ a ∈ as, a ∈ alphabet)
    (h : run g (fun v => v ∈ [start]) as goal) :
    ∃ result, discover g alphabet start goal n = some result := by
  have hm : goal ∈ runFrontier g [start] as := by
    rw [← frontier_refines g [start] as] at h
    exact h
  have hok : accepts g start goal as = true := by
    simp [accepts, hm]
  exact search_complete (accepts g start goal) (sequences alphabet n)
    ⟨as, sequences_complete alphabet n as hlen ha, hok⟩

end LG

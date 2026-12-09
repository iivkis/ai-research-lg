import Std

/-! # Graph-native latent state
Patterns are predicates on vertices. A finite frontier is a concrete
representation of a pattern, with membership semantics (duplicates do not
change meaning). Edges are action-labelled adjacency rows. -/
namespace LG

universe u v

structure Graph (V : Type u) (A : Type v) where
  out : A → V → List V

abbrev Pattern (V : Type u) := V → Prop

def propagate (g : Graph V A) (a : A) (p : Pattern V) : Pattern V :=
  fun dst => ∃ src, p src ∧ dst ∈ g.out a src

def run (g : Graph V A) (p : Pattern V) : List A → Pattern V
  | [] => p
  | a :: rest => run g (propagate g a p) rest

theorem run_append (g : Graph V A) (p : Pattern V) (xs ys : List A) :
    run g p (xs ++ ys) = run g (run g p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    change run g (propagate g a p) (xs ++ ys) =
      run g (run g (propagate g a p) xs) ys
    exact ih (propagate g a p)

theorem propagate_monotone (g : Graph V A) (a : A)
    (p q : Pattern V) (h : ∀ v, p v → q v) :
    ∀ v, propagate g a p v → propagate g a q v := by
  intro v hv
  obtain ⟨src, hs, he⟩ := hv
  exact ⟨src, h src hs, he⟩

theorem propagate_union (g : Graph V A) (a : A) (p q : Pattern V) :
    propagate g a (fun v => p v ∨ q v) =
      (fun v => propagate g a p v ∨ propagate g a q v) := by
  funext v
  apply propext
  constructor
  · rintro ⟨src, hs, he⟩
    rcases hs with hp | hq
    · exact Or.inl ⟨src, hp, he⟩
    · exact Or.inr ⟨src, hq, he⟩
  · intro h
    rcases h with ⟨src, hp, he⟩ | ⟨src, hq, he⟩
    · exact ⟨src, Or.inl hp, he⟩
    · exact ⟨src, Or.inr hq, he⟩

def stepFrontier (g : Graph V A) (a : A) : List V → List V
  | [] => []
  | v :: vs => g.out a v ++ stepFrontier g a vs

theorem mem_stepFrontier (g : Graph V A) (a : A) (xs : List V) (dst : V) :
    dst ∈ stepFrontier g a xs ↔
      propagate g a (fun v => v ∈ xs) dst := by
  induction xs with
  | nil => simp [stepFrontier, propagate]
  | cons x xs ih =>
    rw [stepFrontier, List.mem_append, ih]
    constructor
    · intro h
      rcases h with h | ⟨src, hs, he⟩
      · exact ⟨x, by simp, h⟩
      · exact ⟨src, by simp [hs], he⟩
    · rintro ⟨src, hs, he⟩
      rcases List.mem_cons.mp hs with h | h
      · subst src
        exact Or.inl he
      · exact Or.inr ⟨src, h, he⟩

def runFrontier (g : Graph V A) (xs : List V) : List A → List V
  | [] => xs
  | a :: rest => runFrontier g (stepFrontier g a xs) rest

theorem frontier_refines (g : Graph V A) (xs : List V) (as : List A) :
    (fun v => v ∈ runFrontier g xs as) = run g (fun v => v ∈ xs) as := by
  induction as generalizing xs with
  | nil => rfl
  | cons a rest ih =>
    change (fun v => v ∈ runFrontier g (stepFrontier g a xs) rest) =
      run g (propagate g a (fun v => v ∈ xs)) rest
    rw [ih]
    have h : (fun v => v ∈ stepFrontier g a xs) =
        propagate g a (fun v => v ∈ xs) :=
      funext (fun v => propext (mem_stepFrontier g a xs v))
    rw [h]

/-- Number of enumerated adjacency entries, not wall-clock time.
The frontier may contain duplicates, which are counted as work. -/
def edgeVisits (g : Graph V A) (a : A) : List V → Nat
  | [] => 0
  | v :: vs => (g.out a v).length + edgeVisits g a vs

theorem visits_le (g : Graph V A) (a : A) (D : Nat)
    (h : ∀ v, (g.out a v).length ≤ D) (xs : List V) :
    edgeVisits g a xs ≤ xs.length * D := by
  induction xs with
  | nil => simp [edgeVisits]
  | cons x xs ih =>
    have hx := h x
    simp only [edgeVisits, List.length_cons, Nat.succ_mul]
    omega

/-- Distinguishability is necessary for exact decoding. -/
theorem collision_precludes_decoder (encode : S → Pattern V)
    (decode : Pattern V → S) (h : ∀ s, decode (encode s) = s)
    {x y : S} (hc : encode x = encode y) : x = y := by
  calc
    x = decode (encode x) := (h x).symm
    _ = decode (encode y) := congrArg decode hc
    _ = y := h y

end LG

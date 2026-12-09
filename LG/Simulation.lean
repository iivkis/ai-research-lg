import LG.Latent

/-! # Constructive existence and expressivity
A graph with labelled local transitions can realize every deterministic
controller. Finite controllers give finite graphs. This is a representability
construction, not a claim of efficient compression. The duplicated vertices
are a simple distributed code, not learned semantic representations. -/
namespace LG

universe u v w

structure Controller (S : Type u) (I : Type v) (O : Type w) where
  next : S → I → S
  output : S → O

def encode (s : S) : Pattern (S × Bool) :=
  fun v => v.1 = s

def code (s : S) : List (S × Bool) :=
  [(s, false), (s, true)]

theorem mem_code (s : S) (v : S × Bool) : v ∈ code s ↔ encode s v := by
  rcases v with ⟨x, b⟩
  cases b <;> simp [code, encode]

theorem encode_injective : Function.Injective (encode (S := S)) := by
  intro x y h
  have hp : encode x (x, false) = encode y (x, false) := congrFun h (x, false)
  have hx : encode x (x, false) := rfl
  exact Eq.mp hp hx

def compile (m : Controller S I O) : Graph (S × Bool) I where
  out a v := code (m.next v.1 a)

theorem simulate_step (m : Controller S I O) (s : S) (a : I) :
    propagate (compile m) a (encode s) = encode (m.next s a) := by
  funext v
  apply propext
  constructor
  · rintro ⟨src, hs, he⟩
    have hs' : src.1 = s := hs
    have he' : encode (m.next src.1 a) v :=
      (mem_code (m.next src.1 a) v).mp he
    simpa [hs'] using he'
  · intro hv
    exact ⟨(s, false), rfl, (mem_code (m.next s a) v).mpr hv⟩

def stateAfter (m : Controller S I O) (s : S) : List I → S
  | [] => s
  | a :: rest => stateAfter m (m.next s a) rest

theorem simulate_trace (m : Controller S I O) (s : S) (as : List I) :
    run (compile m) (encode s) as = encode (stateAfter m s as) := by
  induction as generalizing s with
  | nil => rfl
  | cons a rest ih =>
    change run (compile m) (propagate (compile m) a (encode s)) rest =
      encode (stateAfter m (m.next s a) rest)
    rw [simulate_step]
    exact ih (m.next s a)

def readout (m : Controller S I O) (p : Pattern (S × Bool)) (o : O) : Prop :=
  ∃ v, p v ∧ m.output v.1 = o

theorem readout_encode (m : Controller S I O) (s : S) (o : O) :
    readout m (encode s) o ↔ m.output s = o := by
  constructor
  · rintro ⟨v, hv, ho⟩
    have h : v.1 = s := hv
    simpa [h] using ho
  · intro h
    exact ⟨(s, false), rfl, h⟩

theorem behavior_preserved (m : Controller S I O) (s : S) (as : List I) (o : O) :
    readout m (run (compile m) (encode s) as) o ↔
      m.output (stateAfter m s as) = o := by
  rw [simulate_trace, readout_encode]

def vertices : List S → List (S × Bool)
  | [] => []
  | s :: rest => code s ++ vertices rest

theorem vertices_cover (states : List S) (v : S × Bool) (h : v.1 ∈ states) :
    v ∈ vertices states := by
  induction states with
  | nil => simp at h
  | cons s rest ih =>
    rw [vertices, List.mem_append]
    rcases List.mem_cons.mp h with hs | hs
    · exact Or.inl ((mem_code s v).mpr hs)
    · exact Or.inr (ih hs)

theorem vertices_length (states : List S) :
    (vertices states).length = 2 * states.length := by
  induction states with
  | nil => rfl
  | cons s rest ih =>
    simp [vertices, code, ih, Nat.mul_succ, Nat.add_comm]

/-- Finite graph existence with an explicit vertex cover, two destinations per
row, and exact observable behavior for every finite input history.
The input alphabet may also be finite; then all rows admit finite tabulation.
Rows here are defined by the controller transition, not claimed to be a
constant-time materialized adjacency index. -/
theorem finite_agent_exists (m : Controller S I O) (states : List S)
    (cover : ∀ s, s ∈ states) :
    ∃ (g : Graph (S × Bool) I) (vs : List (S × Bool)),
      (∀ v, v ∈ vs) ∧ vs.length = 2 * states.length ∧
      (∀ a v, (g.out a v).length = 2) ∧
      ∀ s as o, readout m (run g (encode s) as) o ↔
        m.output (stateAfter m s as) = o := by
  refine ⟨compile m, vertices states, ?_, vertices_length states, ?_, ?_⟩
  · intro v
    exact vertices_cover states v (cover v.1)
  · intro a v
    rfl
  · intro s as o
    exact behavior_preserved m s as o

end LG

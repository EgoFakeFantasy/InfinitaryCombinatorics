import InfinitaryCombinatorics.Forcing.MadDominating

/-!
# The trace of the Laver ideal

Chodounský and Guzmán, *Indestructibility of ideals and MAD families*,
APAL 172 (2021), 102905, pp. 3–4, Definition 5 and Theorem 6(3).
We use the same reverse-chronological coding of initial segments as
the Miller trace. The generators are sets of paths guessed infinitely
often, where the guesses at a node form an initial segment of ℕ.
-/
namespace InfinitaryCombinatorics.Forcing.MadLaver
open Set SetIdeal
open MadMiller (path path_length Often)

abbrev Test := List ℕ → ℕ

/-- A Laver-null generator, with g(s) identified with the initial segment
of natural numbers below it. -/
def guessed (g : Test) : Set (ℕ → ℕ) :=
  {x | ∀ k : ℕ, ∃ n ≥ k, x n < g (path x n)}

/-- Countably many tests reduce to one, by bounding the first n at
each node of length n. No fixed height is assumed across these tests. -/
theorem one_test (s : Set (ℕ → ℕ)) :
    (∃ g, s ⊆ guessed g) ↔ ∃ u : ℕ → Test, s ⊆ ⋃ i, guessed (u i) := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨fun _ => g,fun x hx => mem_iUnion.mpr ⟨0,h hx⟩⟩
  rintro ⟨u,h⟩
  refine ⟨fun t => (Finset.range (t.length + 1)).sup fun i => u i t,fun x hx k => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h hx)
  obtain ⟨n,hn,lt⟩ := hi (max i k)
  exact ⟨n,(le_max_right _ _).trans hn,lt.trans_le (Finset.le_sup
    (f := fun j => u j (path x n)) (Finset.mem_range.mpr
      (by rw [path_length]; exact Nat.lt_succ_of_le ((le_max_left _ _).trans hn))))⟩

/-- One natural number for every node, independently of membership
of that node on the path that is ultimately read. -/
def walk (g : Test) : ℕ → List ℕ
  | 0 => []
  | n + 1 => g (walk g n) :: walk g n

theorem walk_eq (g : Test) (n : ℕ) :
    walk g n = path (fun i => g (walk g i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change g (walk g n) :: walk g n =
      g (walk g n) :: path (fun i => g (walk g i)) n
    exact congrArg (List.cons _) ih

/-- In particular no countable family of generators covers Baire space. -/
theorem escape (g : Test) : ∃ x, x ∉ guessed g := by
  refine ⟨fun i => g (walk g i),fun hit => ?_⟩
  obtain ⟨i,_,lt⟩ := hit 0
  change g (walk g i) < g (path (fun t => g (walk g t)) i) at lt
  rw [← walk_eq] at lt
  exact lt_irrefl _ lt

theorem guessed_mono {g h : Test} (le : g ≤ h) : guessed g ⊆ guessed h := by
  intro x hx n
  obtain ⟨m,hm,lt⟩ := hx n
  exact ⟨m,hm,lt.trans_le (le _)⟩

def trace : SetIdeal (List ℕ) where
  Small W := ∃ g, {x | Often {w | W w} x} ⊆ guessed g
  empty_small := by
    refine ⟨0,fun _ h => ?_⟩
    obtain ⟨_,_,h'⟩ := h 0
    exact False.elim h'
  subset_small := by
    rintro W U ⟨g,hg⟩ h
    refine ⟨g,fun x hx => hg fun n => ?_⟩
    obtain ⟨i,hi,e⟩ := hx n
    exact ⟨i,hi,h _ e⟩
  union_small := by
    rintro W U ⟨g,hg⟩ ⟨f,hf⟩
    refine ⟨g ⊔ f,fun x hx => ?_⟩
    by_cases h : Often {t | W t} x
    · exact guessed_mono le_sup_left (hg h)
    unfold Often at h
    push Not at h
    obtain ⟨N,hN⟩ := h
    refine guessed_mono le_sup_right (hf fun n => ?_)
    obtain ⟨m,hm,e⟩ := hx (max n N)
    exact ⟨m,(le_max_left _ _).trans hm,e.resolve_left (hN m ((le_max_right _ _).trans hm))⟩

theorem trace_iff (W : Set (List ℕ)) :
    trace.Small (· ∈ W) ↔ ∃ u : ℕ → Test, {x | Often W x} ⊆ ⋃ i, guessed (u i) :=
  one_test _

theorem trace_admissible : Admissible trace := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨x,hx⟩ := escape g
    exact hx (hg (show Often univ x from fun n => ⟨n,le_rfl,mem_univ _⟩))
  intro s
  refine ⟨0,fun x hx => ?_⟩
  obtain ⟨n,hn,e⟩ := hx (s.length + 1)
  exact False.elim (Nat.not_succ_le_self s.length (hn.trans_eq
    ((path_length x n).symm.trans (congrArg List.length (mem_singleton_iff.mp e)))))

private def lastPair : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | i :: s => (s.length,i)

/-- A direct reduction: the last coordinate of the node on its
length row. In particular no representation theorem for forcings
is needed for this implication. -/
theorem square_below : Katetov finiteSquare trace := by
  refine ⟨lastPair,fun a ha => ?_⟩
  obtain ⟨f,k,hf⟩ := IdealEscape.bound_rows ha
  refine ⟨fun s => f s.length,fun x hx j => ?_⟩
  obtain ⟨n,hn,e⟩ := hx (max j k + 1)
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ hn).elim
  | succ n =>
    obtain ⟨le,ge⟩ := max_le_iff.mp (Nat.le_of_succ_le_succ hn)
    change ((path x n).length,x n) ∈ a at e
    rw [path_length] at e
    exact ⟨n,le,by change x n < f (path x n).length; rw [path_length]; exact hf n ge _ e⟩

end InfinitaryCombinatorics.Forcing.MadLaver

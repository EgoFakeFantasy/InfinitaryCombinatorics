import InfinitaryCombinatorics.MAD.MillerEscape

/-!
# Positive sets with bounded Miller trace

Brendle–Yatabe Lemma 3.6.2, in a form allowing arbitrary node
labels, including repetitions. Any positive set for a lower
semicontinuous exhaustive ideal can be thinned to a positive subset
whose image misses all branches outside a single pointwise box.
-/

namespace InfinitaryCombinatorics.Forcing.Random.MillerSeparation

open Set SetIdeal Invariants
open scoped ENNReal NNReal
noncomputable section


open MadMiller

def entry (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: t => if t.length = k then a else entry k t

theorem entry_path {k n : ℕ} (x : ℕ → ℕ) (l : k < n) : entry k (path x n) = x k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [path,entry,path_length]
    split
    · subst n; rfl
    · exact ih (by omega)

/-- A branch witnessing infinitely many distinct heights can be read
off at any fixed coordinate away from any finite set of input indices. -/
theorem read_away {f : ℕ → List ℕ} {b : Set ℕ} {x : ℕ → ℕ}
    (often : Often (f '' b) x) (k : ℕ) {d : Set ℕ} (fin : d.Finite) :
    ∃ i ∈ b, i ∉ d ∧ entry k (f i) = x k := by
  obtain ⟨m,hm⟩ := (fin.image (fun i => (f i).length)).bddAbove
  obtain ⟨n,hn,i,hi,hf⟩ := often (max m k + 1)
  refine ⟨i,hi,?_,hf.symm ▸ entry_path x (by omega : k < n)⟩
  intro hd
  have le : (f i).length ≤ m := hm (mem_image_of_mem _ hd)
  rw [hf,path_length] at le
  omega

theorem bounded_image {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ) (sc : LowerSC φ)
    {s : Set ℕ} (pos : Positive h.exh s) (f : ℕ → List ℕ) :
    ∃ b ⊆ s, Positive h.exh b ∧ trace.Small (· ∈ f '' b) := by
  obtain ⟨b,sub,p,disj⟩ := coordinate_dichotomy h sc pos (fun k i => entry k (f i))
  refine ⟨b,sub,p,?_⟩
  rcases disj with ⟨k,escape⟩ | ⟨a,bounds⟩
  · refine ⟨fun _ => 0,fun x hx => ?_⟩
    obtain ⟨i,hi,away,eq⟩ := read_away hx k (escape (x k + 1))
    exact (away ⟨hi,eq.trans_lt (Nat.lt_succ_self _)⟩).elim
  · refine ⟨a,fun x hx => ⟨0,fun k _ => ?_⟩⟩
    obtain ⟨i,hi,away,eq⟩ := read_away hx k (bounds k)
    exact (lt_of_not_ge fun no => away ⟨hi,no.trans_eq eq.symm⟩).le

end
end InfinitaryCombinatorics.Forcing.Random.MillerSeparation

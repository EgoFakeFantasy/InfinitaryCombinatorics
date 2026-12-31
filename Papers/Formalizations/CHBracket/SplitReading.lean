import Formalizations.CHBracket.SacksStep
import Formalizations.CHBracket.SegmentReading

/-!
# Reading splits and choosing a nested sequence of words

The decision for an absent node is used only to obtain a total
locally constant function. Along every path induction rules out
the absent case by a finite Boolean meet.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Trees

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s : WithTop Λ}
  {H : Type} [Preorder H] {G : Segment D s H} {p : Step H} {q : H}

structure Reading (G : Segment D s H) (p : Step H) (q : H) where
  le : q ≤ p.base
  choose : ∀ u, A Λ → Option (Split u)
  info : ∀ u, Flat (choose u) ∧ EarlyAt s (choose u) ∧
    ∀ x, G.At q x (p.query u (choose u x))

theorem read_splits [WellFoundedLT Λ] [OrderBot Λ] (G : Segment D s H) (p : Step H) :
    ∃ q, Nonempty (Reading G p q) := by
  obtain ⟨q,l,F,h⟩ := G.read _ p.query p.cover
  exact ⟨q,⟨⟨l,F,h⟩⟩⟩

namespace Reading
variable (R : Reading G p q)

def expand (x : A Λ) (u : WordCode) (b : Bool) : WordCode :=
  match R.choose u x with
  | none => u
  | some d => d.child b

def code (x : A Λ) (z : X) : ℕ → WordCode
  | 0 => root
  | n+1 => R.expand x (code x z n) (z n)

theorem advance {x : A Λ} {u : WordCode} (h : G.At q x (p.tree u)) :
    ∃ d : Split u, R.choose u x = some d ∧
      ∀ b, R.expand x u b = d.child b ∧ G.At q x (p.tree (d.child b)) := by
  have k := (R.info u).2.2 x
  cases e : R.choose u x with
  | none =>
    rw [e] at k
    exact (h.ne k).elim
  | some d =>
    rw [e] at k
    refine ⟨d,rfl,fun b => ⟨by simp [expand,e],?_⟩⟩
    cases b
    · exact k.mono inf_le_left
    exact k.mono inf_le_right

theorem live (x : A Λ) (z : X) (n : ℕ) : G.At q x (p.tree (R.code x z n)) := by
  induction n with
  | zero =>
    rw [code,p.empty]
    exact G.at_of_le (cone_mono R.le) _
  | succ n ih =>
    obtain ⟨d,_,a⟩ := R.advance ih
    rw [code,(a (z n)).1]
    exact (a (z n)).2

theorem next (x : A Λ) (z : X) (n : ℕ) :
    Shorter (R.code x z n) (R.code x z (n+1)) ∧
      (R.code x z n).1 < (R.code x z (n+1)).1 := by
  obtain ⟨d,_,a⟩ := R.advance (R.live x z n)
  rw [code,(a (z n)).1]
  exact ⟨d.sub _,d.longer _⟩

theorem nested (x : A Λ) (z : X) {n m : ℕ} (l : n ≤ m) :
    Shorter (R.code x z n) (R.code x z m) := by
  induction l with
  | refl => exact shorter_refl _
  | step _ ih => exact ih.trans (R.next x z _).1

theorem length (x : A Λ) (z : X) (n : ℕ) : n ≤ (R.code x z n).1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (R.next x z n).2)

end Reading

end Trees

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

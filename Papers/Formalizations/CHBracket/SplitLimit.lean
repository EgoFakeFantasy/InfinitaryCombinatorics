import Formalizations.CHBracket.SplitReading

/-!
# Branches through the read splitting systems

For every address the two children separate the next two possible
bits. The output belongs to each chosen cylinder. Its finite prefixes
are individually forced on neighbourhoods of the address.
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

namespace Reading
variable (R : Reading G p q)

def real (x : A Λ) (z : X) : X := fun k => pad (R.code x z (k+1)).2 k

theorem trace (x : A Λ) (z : X) (n : ℕ) : Has (R.code x z n) (R.real x z) := by
  funext j
  let m := max n (j.val + 1)
  let w := pad (R.code x z m).2
  have a : Has (R.code x z n) w := (R.nested x z (le_max_left _ _)).2 _ (has_pad _)
  have b : Has (R.code x z (j.val+1)) w :=
    (R.nested x z (le_max_right _ _)).2 _ (has_pad _)
  exact ((has_agree (has_pad _) b) _ (R.length x z (j.val+1))).trans (congrFun a j)

theorem through_tree (x : A Λ) (z : X) {u : WordCode} (h : Has u (R.real x z)) :
    G.At q x (p.tree u) :=
  (R.live x z u.1).mono (p.short (has_shorter h (R.trace x z _) (R.length x z _)))

theorem equal_code (x : A Λ) {z w : X} {n} (e : Agree n z w) :
    R.code x z n = R.code x w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [code,code,ih (e.shorten n.le_succ),e n n.lt_succ_self]

theorem lip (x : A Λ) {z w : X} {n} (e : Agree n z w) :
    Agree n (R.real x z) (R.real x w) := by
  have k := R.trace x w n
  rw [← R.equal_code x e] at k
  exact (has_agree (R.trace x z n) k).shorten (R.length x z n)

theorem inj (x : A Λ) : Function.Injective (R.real x) := by
  intro z w he
  by_contra hn
  obtain ⟨n,e,l⟩ := Agree.split hn
  obtain ⟨d,_,a⟩ := R.advance (R.live x z n)
  have u := R.trace x z (n+1)
  have v := R.trace x w (n+1)
  rw [code,(a (z n)).1,he] at u
  rw [code,← R.equal_code x e,(a (w n)).1] at v
  cases h : z n <;> cases k : w n <;> simp only [h,k] at u v l
  · exact l rfl
  · exact d.apart _ u v
  · exact d.apart _ v u
  exact l rfl

end Reading

end Trees

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

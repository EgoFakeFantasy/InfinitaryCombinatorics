import Formalizations.CHBracket.Segments

/-!
# Binary nodes and explicit splitting witnesses

A word records its own length. A witness at a node specifies two
strictly longer extensions with disjoint cylinders.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Trees

def node (x : X) (n : ℕ) : WordCode := ⟨n,clip n x⟩

def root : WordCode := node default 0

def Has (u : WordCode) (x : X) : Prop := clip u.1 x = u.2

def Shorter (u v : WordCode) : Prop := u.1 ≤ v.1 ∧ ∀ x, Has v x → Has u x

theorem has_node (x : X) (n : ℕ) : Has (node x n) x := rfl
theorem has_pad (u : WordCode) : Has u (pad u.2) := clip_pad _
theorem has_root (x : X) : Has root x := funext fun i => Fin.elim0 i

theorem has_agree {x y : X} {u : WordCode} (h : Has u x) (k : Has u y) :
    Agree u.1 x y := Agree.of_clip (h.trans k.symm)

theorem shorter_root (u : WordCode) : Shorter root u := ⟨Nat.zero_le _,fun x _ => has_root x⟩
theorem shorter_refl (u : WordCode) : Shorter u u := ⟨le_rfl,fun _ h => h⟩

theorem Shorter.trans {u v w : WordCode} (h : Shorter u v) (k : Shorter v w) : Shorter u w :=
  ⟨h.1.trans k.1,fun _ e => h.2 _ (k.2 _ e)⟩

theorem has_shorter {u v : WordCode} {x : X} (h : Has u x) (k : Has v x) (l : u.1 ≤ v.1) :
    Shorter u v :=
  ⟨l,fun _ e => ((has_agree e k).shorten l).clip_eq.trans h⟩

structure Split (u : WordCode) where
  child : Bool → WordCode
  sub : ∀ b, Shorter u (child b)
  longer : ∀ b, u.1 < (child b).1
  apart : ∀ x, Has (child false) x → Has (child true) x → False

theorem split_at {u : WordCode} {x y : X} (hx : Has u x) (hy : Has u y) (ne : x ≠ y) :
    ∃ d : Split u, Has (d.child false) x ∧ Has (d.child true) y := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  let n := max u.1 k + 1
  have un : u.1 < n := Nat.lt_succ_of_le (le_max_left _ _)
  have kn : k < n := Nat.lt_succ_of_le (le_max_right _ _)
  let c (b : Bool) := if b then node y n else node x n
  have sub (b) : Shorter u (c b) := by
    cases b
    · exact has_shorter hx (has_node x n) un.le
    exact has_shorter hy (has_node y n) un.le
  have longer (b) : u.1 < (c b).1 := by cases b <;> exact un
  have apart (z) (a : Has (c false) z) (b : Has (c true) z) : False := by
    have e := has_agree (has_node x n) a
    have f := has_agree b (has_node y n)
    exact hk ((e k kn).trans (f k kn))
  exact ⟨⟨c,sub,longer,apart⟩,rfl,rfl⟩

instance (u : WordCode) : Nonempty (Split u) := by
  obtain ⟨y,e,ne⟩ := Agree.two (pad u.2) u.1
  obtain ⟨d,_⟩ := split_at (has_pad u) (e.clip_eq.symm.trans (clip_pad u.2)) ne
  exact ⟨d⟩

end Trees

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

import Formalizations.CHBracket.Uniform
import Formalizations.CHBracket.History

/-!
# One level of the binary construction in Lemma 6.2

The first coordinate splits before the new history bit is introduced.
Each separating bit is explicitly bounded by the next cylinder length.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.FusionTree
open Set Selection History
noncomputable section

variable {I C : Type} [LinearOrder I] {π : ℕ → I}
  {H : Set X} {U : Region} {d : C × C} {f : Z → Z → C} {n : ℕ}

structure Node (π : ℕ → I) (H : Set X) (U : Region) (n : ℕ) where
  s : X
  v : Word n → X
  r : ℕ
  depth : n ≤ r
  inside : region s r ≤ U
  mem : ∀ a, v a ∈ H
  respect : Respects π v

def Node.Near (q : Node π H U n) (a : Word n) (x : Z) : Prop :=
  Agree q.r q.s x.1 ∧ Agree q.r (q.v a) x.2

structure Step (f : Z → Z → C) (d : C × C) (q : Node π H U n)
    (B : Bool → Node π H U (n+1)) : Prop where
  inc (e : Bool) : q.r ≤ (B e).r
  first (e : Bool) : Agree q.r q.s (B e).s
  tail (e : Bool) (a : Word (n+1)) : Agree q.r (q.v (prev a)) ((B e).v a)
  separate : ∃ k, (∀ e, k < (B e).r) ∧ (B false).s k ≠ (B true).s k
  apart (e : Bool) (a b : Word (n+1)) :
    Same π (π n) (prev a) (prev b) → bit a ≠ bit b →
    ∃ k < (B e).r, π k = π n ∧ (B e).v a k ≠ (B e).v b k
  color (a b : Word (n+1)) (x y : Z) : prev a = prev b →
    (B false).Near a x → (B true).Near b y → (f x y,f y x) = d

theorem root (π : ℕ → I) (ne : H.Nonempty) (U : Region) : Nonempty (Node π H U 0) := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨U,r,x,rfl⟩ := U
  exact ⟨⟨x,fun _ => y,r,Nat.zero_le _,le_rfl,fun _ => hy,fun _ _ _ _ _ _ => rfl⟩⟩

/-- First shrink the first-coordinate cylinders and the old history
neighbourhoods so every matching rectangle has the selected pair of colours. -/
theorem rectangles (read : Reads f) (un : Uniform f H U d) (q : Node π H U n) :
    ∃ (s : Bool → X) (m : ℕ), q.r ≤ m ∧ (∀ e, Agree q.r q.s (s e)) ∧
      (∃ k < m, s false k ≠ s true k) ∧
      ∀ (a : Word n) (x y : Z), Agree m (s false) x.1 → Agree m (q.v a) x.2 →
        Agree m (s true) y.1 → Agree m (q.v a) y.2 → (f x y, f y x) = d := by
  obtain ⟨s,t,⟨hs,ht,ne⟩,ok⟩ := un (Word n) q.v q.mem (region q.s q.r) q.inside
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  choose r hr using fun a => read (s,q.v a) (t,q.v a) ne
  choose l hl using fun a => read (t,q.v a) (s,q.v a) ne.symm
  obtain ⟨R,hR⟩ := Finite.exists_le r
  obtain ⟨L,hL⟩ := Finite.exists_le l
  let m := max (max q.r (k+1)) (max R L)
  let u : Bool → X := fun b => if b then t else s
  refine ⟨u,m,by unfold m; omega,?_,⟨k,by unfold m; omega,hk⟩,?_⟩
  · intro e
    cases e
    · exact Agree.of_cylinder hs
    · exact Agree.of_cylinder ht
  intro a x y ha hb hc he
  have h₁ : r a ≤ m := (hR a).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : l a ≤ m := (hL a).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [hr a x y (ha.shorten h₁) (hb.shorten h₁) (hc.shorten h₁) (he.shorten h₁),
    hl a y x (hc.shorten h₂) (he.shorten h₂) (ha.shorten h₂) (hb.shorten h₂)]
  exact ok a

theorem next (read : Reads f) (un : Uniform f H U d) (split : CanSplit π H)
    (q : Node π H U n) : ∃ B, Step f d q B := by
  obtain ⟨s,m,le,hs,⟨k,hkm,ne⟩,ok⟩ := rectangles read un q
  obtain ⟨b,res,hb⟩ := History.copy split q.v q.mem q.respect (π n) m
  obtain ⟨l,sep⟩ := separated (π n) (fun a => (hb a).2.2.2) q.respect
  let R := max m (max l (n+1))
  have lm : m ≤ R := le_max_left _ _
  have ll : l ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have lg : n+1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hin (e) : region (s e) R ≤ U := by
    intro y hy
    exact q.inside ((hs e).trans ((Agree.of_cylinder hy).shorten (le.trans lm))).cylinder
  have mem (a : Word (n+1)) : grow q.v b a ∈ H := by
    unfold grow
    split
    · exact (hb _).1
    · exact q.mem _
  have keep (a : Word (n+1)) : Agree m (q.v (prev a)) (grow q.v b a) := by
    unfold grow
    split
    · exact (hb _).2.1
    · exact Agree.refl _ _
  let B (e : Bool) : Node π H U (n+1) :=
    ⟨s e,grow q.v b,R,lg,hin e,mem,
      grow_respects q.respect res (fun a => (hb a).2.2.1)⟩
  refine ⟨B,fun _ => le.trans lm,hs,fun _ a => (keep a).shorten le,
    ⟨k,fun _ => hkm.trans_le lm,ne⟩,?_,?_⟩
  · intro _ a c h e
    obtain ⟨j,hj,eq,neq⟩ := sep a c h e
    exact ⟨j,hj.trans_le ll,eq,neq⟩
  intro a c x y eq hx hy
  refine ok (prev a) x y (hx.1.shorten lm) ((keep a).trans (hx.2.shorten lm))
    (hy.1.shorten lm) ?_
  rw [eq]
  exact (keep c).trans (hy.2.shorten lm)

end
end InfinitaryCombinatorics.Formalizations.CHBracket.FusionTree

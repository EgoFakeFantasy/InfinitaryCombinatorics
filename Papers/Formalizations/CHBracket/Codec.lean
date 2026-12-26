import Formalizations.CHBracket.Bounds
import Formalizations.CHBracket.Uniformize

/-!
# Countable codes for the family of two-colour embeddings

A row of the code gives both next output bits on all input prefixes
of that length, two inverse bounds and the ordered pair of colours.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Codec
variable {I C : Type} [LinearOrder I] {π : ℕ → I} {J : Z → Z}

abbrev Row (C : Type) (n : ℕ) :=
  (Word (n+1) → Word (n+1) → Bool × Bool) × ℕ × ℕ × C × C
abbrev Code (C : Type) := ∀ n, Row C n

def dig (u : Code C) (a : Z) (n : ℕ) :=
  (u n).1 (clip (n+1) a.1) (clip (n+1) a.2)

def val (u : Code C) (a : Z) : Z :=
  (fun n => (dig u a n).1,fun n => (dig u a n).2)

def palette (u : Code C) := (u 0).2.2.2

theorem tame (u : Code C) : Tame (val u) := by
  intro n a b h
  have e (i) (hi : i < n) : dig u a i = dig u b i := by
    rw [dig,dig,(h.shorten (Nat.succ_le_of_lt hi)).1.clip_eq,
      (h.shorten (Nat.succ_le_of_lt hi)).2.clip_eq]
  exact ⟨fun i hi => congrArg Prod.fst (e _ hi),fun i hi => congrArg Prod.snd (e _ hi)⟩

theorem cont (u : Code C) : Continuous (val u) :=
  (continuous_of_agree (f := fun z => (val u z).1)
    fun n => ⟨n,fun _ _ a b => (tame u n _ _ ⟨a,b⟩).1⟩).prodMk
      (continuous_of_agree fun n => ⟨n,fun _ _ a b => (tame u n _ _ ⟨a,b⟩).2⟩)

theorem close {u v : Code C} {m : ℕ} (e : Witness.EqTo m u v) (a) :
    Close m (val u a) (val v a) := by
  have l (i) (h : i < m) : dig u a i = dig v a i := by rw [dig,dig,e i h]
  exact ⟨fun i hi => congrArg Prod.fst (l i hi),fun i hi => congrArg Prod.snd (l i hi)⟩

def Valid (π : ℕ → I) (f : Z → Z → C) (u : Code C) : Prop :=
  Iterated π (val u) ∧
  (∀ n, FirstBound (val u) n (u n).2.1) ∧
  (∀ n, TailBound π (val u) n (u n).2.2.1) ∧
  ∀ a b, Match a b → f (val u a) (val u b) = (palette u).1 ∨
    f (val u a) (val u b) = (palette u).2

theorem encode (d : C × C) (it : Iterated π J) (lip : Tame J) :
    ∃ u : Code C, val u = J ∧ palette u = d ∧
      (∀ n, FirstBound J n (u n).2.1) ∧ ∀ n, TailBound π J n (u n).2.2.1 := by
  choose a ha using first_bound it
  choose b hb using tail_bound it
  let u : Code C := fun n =>
    (fun x y => ((J (pad x,pad y)).1 n,(J (pad x,pad y)).2 n),a n,b n,d)
  refine ⟨u,?_,rfl,ha,hb⟩
  funext z
  have h (n) := lip (n+1) z (pad (clip (n+1) z.1),pad (clip (n+1) z.2))
    ⟨Agree.pad_clip _ _,Agree.pad_clip _ _⟩
  exact Prod.ext (funext fun n => ((h n).1 n (Nat.lt_succ_self _)).symm)
    (funext fun n => ((h n).2 n (Nat.lt_succ_self _)).symm)

open FusionTree Selection

theorem exists_valid [WellFoundedLT I] [Countable I] [Finite C]
    (fair : Fair π) {f : Z → Z → C} (read : Reads f) : ∃ u, Valid π f u := by
  obtain ⟨U,d,H,ne,split,un⟩ := uniform fair f
  choose B ok using fun (n : ℕ) (q : Node π H U n) => next read un split q
  let T : FusionTree.Tree π H U f d :=
    ⟨(FusionTree.root π ne U).some,fun {_} q => B _ q,fun q => ok _ q⟩
  obtain ⟨u,e,k,a,b⟩ := encode d T.iterated (fun n x y h => T.modulus n x y h.1 h.2)
  refine ⟨u,?_⟩
  rw [Valid,e,k]
  exact ⟨T.iterated,a,b,fun _ _ h => T.bound h⟩

end Codec

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

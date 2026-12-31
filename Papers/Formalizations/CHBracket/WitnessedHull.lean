import Formalizations.CHBracket.StrongSource
import Formalizations.CHBracket.CommonTables

/-!
# Choosing one source for all the operations requested by a name

Retain the actual model and both elementary embeddings when constructing
the hull used by the Boolean proof. The source may depend on the name.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

open Reflection InternalPower

structure Realized (κ : Cardinal.{0}) where
  S : Source κ
  inc : κ.IsInaccessible
  size : S.W.U.card = κ
  layer : ZFSet.vonNeumann κ.ord ∈ S.W.U
  listed : S.Listed
  prepared : S.C.Prepared inc
  later : ∃ f ∈ S.C.S, ∀ i, i < f i

abbrev Realized.hull (P : Realized κ) : Hull κ :=
  P.S.C.build P.inc P.prepared P.later

variable {L : World → Prop}

theorem Supply.withGraphs (h : Supply κ L) {a : Z} (t : Light κ a)
    {Y : Type} (size : #Y ≤ κ) (f : Y → Stage κ → Stage κ) :
    ∃ S : Source κ, S.W.U.card = κ ∧ ZFSet.vonNeumann κ.ord ∈ S.W.U ∧
      S.Listed ∧ a ∈ S.W.U ∧ L S.W ∧ ∀ y, graph (f y) ∈ S.W.U := by
  have u := h.1.aleph0_lt
  let F := ZFSet.range fun y => graph (f y)
  have l : Light κ F := light_sequence u.le size fun _ => graph_light u.le _
  obtain ⟨S,c,r,e,v⟩ := h.2 _ ((t.pair u.le (pairList_light u)).pair u.le l)
  have project {x y : Z} (m : x.pair y ∈ S.W.U) : x ∈ S.W.U ∧ y ∈ S.W.U := by
    have k : ({x,y} : Z) ∈ S.W.U := World.down m (ZFSet.mem_pair.mpr (.inr rfl))
    exact ⟨World.down k (ZFSet.mem_pair.mpr (.inl rfl)),World.down k (ZFSet.mem_pair.mpr (.inr rfl))⟩
  obtain ⟨q,d⟩ := project e
  obtain ⟨p,g⟩ := project q
  exact ⟨S,c,r,g,p,v,fun y => World.down d (ZFSet.mem_range.mpr ⟨y,rfl⟩)⟩

theorem Supply.realize (h : Supply κ L) {a : Z} (t : Light κ a)
    (D : Set (Operation κ)) (size : #D ≤ κ) :
    ∃ P : Realized κ, a ∈ P.S.W.U ∧ L P.S.W ∧ ∀ d ∈ D, P.hull.Supports d := by
  have hκ := h.1
  let := noMax hκ.aleph0_lt
  choose later hl using fun i : Stage κ => exists_gt i
  obtain ⟨b,onto⟩ := tuples hκ
  let Y := (Option Bool ⊕ ℕ) ⊕ D
  have small : #Y ≤ κ := by
    have l : #(Option Bool ⊕ ℕ) ≤ κ := mk_le_aleph0.trans hκ.aleph0_lt.le
    dsimp only [Y]
    rw [mk_sum,lift_id,lift_id]
    exact (add_le_add l size).trans_eq (add_eq_self hκ.aleph0_lt.le)
  let request : Y → Stage κ → Stage κ
    | .inl (.inl none) => later
    | .inl (.inl (some false)) => Measured.firstCoord hκ
    | .inl (.inl (some true)) => Measured.secondCoord hκ
    | .inl (.inr n) => fun i => b i n
    | .inr d => fun i => d.val (b i)
  obtain ⟨S,c,r,l,e,v,g⟩ := h.withGraphs t small request
  have p : S.C.Prepared hκ := ⟨g (.inl (.inl (some false))),g (.inl (.inl (some true)))⟩
  refine ⟨⟨S,hκ,c,r,l,p,later,g (.inl (.inl none)),hl⟩,e,v,fun d hd => ?_⟩
  exact S.C.apply_operation hκ.aleph0_lt onto (fun n => g (.inl (.inr n))) d (g (.inr ⟨d,hd⟩))

theorem Supply.choose (h : Supply κ L) {a : Z} (t : Light κ a) {Q : Hull κ → Prop}
    (q : ∀ᶠ M in fine h.1, Q M) :
    ∃ P : Realized κ, a ∈ P.S.W.U ∧ L P.S.W ∧ Q P.hull := by
  obtain ⟨D,d,s⟩ := q
  obtain ⟨P,p,l,m⟩ := h.realize t D d
  exact ⟨P,p,l,s _ m⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

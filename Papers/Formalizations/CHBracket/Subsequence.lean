import Formalizations.CHBracket.Varying
import Formalizations.CHBracket.Selector

/-!
# Choosing an increasing subsequence of cofinally many events

Below a suitably chosen condition each earlier block has only
finitely many possible pieces. At a countable stage their ordinal
indices have a common strict bound. This permits the construction
of a name of length ω₁ without choosing a generic filter.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {a : Full D}
  {Y : OmegaOne → Type} {T : Type} {b : T → Full D}

theorem strict_bound {S : Set OmegaOne} (small : S.Countable) :
    ∃ ν : OmegaOne, ∀ η ∈ S, η < ν := by
  by_contra! bad
  have co : IsCofinal S := fun i => bad i
  exact aleph0_lt_aleph_one.not_ge ((cofinal_size co).ge.trans
    (le_aleph0_iff_set_countable.mpr small))

variable [OrderBot Λ] [WellFoundedLT Λ]

theorem bound_blocks {η : OmegaOne} (f : T → OmegaOne) (W : Past η (Block a b))
    {r : Full D} (l : r ≤ a) :
    ∃ q ≤ r, ∃ ν : OmegaOne, ∀ i, ∀ t ∈ (W i).parts, Compatible q (b t) → f t < ν := by
  have : Countable (Iio η) := (pred_countable η).to_subtype
  obtain ⟨q,k,h⟩ := read_blocks W l
  have small : (⋃ i, f '' range (h i).pick).Countable :=
    countable_iUnion fun i => ((h i).flat.finite_range.image f).countable
  obtain ⟨ν,bd⟩ := strict_bound small
  refine ⟨q,k,ν,?_⟩
  rintro i t m ⟨d,u,v⟩
  exact bd _ (mem_iUnion.mpr ⟨i,t,⟨_,((h i).agrees m u v default).1⟩,rfl⟩)

structure ChoicePiece (D : Λ → Type) [∀ i, Inhabited (D i)] (Y : OmegaOne → Type) where
  base : Full D
  idx : OmegaOne
  entry : Y idx

abbrev ChoiceBlock (a : Full D) (Y : OmegaOne → Type) :=
  Block a (ChoicePiece.base (D := D) (Y := Y))

def cofinalEvents (a : Full D) (e : ∀ i, Y i → Completion (Full D)) :=
  ∀ ν : OmegaOne, cone a ≤ ⨆ i : Ici ν, ⨆ y, e i.val y

variable {e : ∀ i, Y i → Completion (Full D)}

omit [OrderBot Λ] [WellFoundedLT Λ] in
theorem cofinalEvents.next (h : cofinalEvents a e) (ν : OmegaOne) {q : Full D} (k : q ≤ a) :
    ∃ t : ChoicePiece D Y, t.base ≤ q ∧ ν ≤ t.idx ∧ cone t.base ≤ e t.idx t.entry := by
  obtain ⟨r,l,i,s⟩ := cone_le_iSup_iff.mp (h ν) q k
  obtain ⟨p,u,y,v⟩ := cone_le_iSup_iff.mp s r le_rfl
  exact ⟨⟨p,i.val,y⟩,u.trans l,i.property,v⟩

theorem cofinalEvents.sequence (h : cofinalEvents a e) :
    ∃ W : OmegaOne → ChoiceBlock a Y,
      (∀ α, ∀ t ∈ (W α).parts, cone t.base ≤ e t.idx t.entry) ∧
      ∀ α β, α < β → ∀ t ∈ (W α).parts, ∀ u ∈ (W β).parts,
        Compatible t.base u.base → t.idx < u.idx := by
  obtain ⟨ν,_⟩ := strict_bound (S := ∅) countable_empty
  obtain ⟨t,_⟩ := h.next ν (le_refl a)
  have : Nonempty (ChoiceBlock a Y) := Block.one (t := {t with base := a}) rfl
  let ok (η : OmegaOne) (p : Past η (ChoiceBlock a Y)) (u : ChoicePiece D Y) :=
    cone u.base ≤ e u.idx u.entry ∧
      ∀ i, ∀ w ∈ (p i).parts, Compatible w.base u.base → w.idx < u.idx
  let R (η : OmegaOne) (p : Past η (ChoiceBlock a Y)) (w : ChoiceBlock a Y) :=
    ∀ u ∈ w.parts, ok η p u
  have step (η p) : ∃ w, R η p w := by
    apply Block.build
    intro r l
    obtain ⟨q,k,i,bd⟩ := bound_blocks ChoicePiece.idx p l
    obtain ⟨u,le,high,mem⟩ := h.next i (k.trans l)
    refine ⟨u,le.trans k,mem,?_⟩
    rintro j w m ⟨d,v,f⟩
    exact (bd j w m ⟨d,f.trans le,v⟩).trans_le high
  obtain ⟨W,p⟩ := select_history R (fun η q _ => step η q)
  exact ⟨W,fun α u m => (p α u m).1,fun α β l v n u m => (p β u m).2 ⟨α,l⟩ v n⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

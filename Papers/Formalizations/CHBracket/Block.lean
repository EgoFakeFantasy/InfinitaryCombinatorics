import Formalizations.CHBracket.AddRow

/-!
# Mixing witnesses on a maximal family of incompatible prefixes

Pieces contain the exact ground condition on which the witness
applies. The chain condition bounds the number of pieces by a
cardinal strictly below the critical point.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Q T : Type} [Preorder Q]

structure Block (a : Q) (b : T → Q) where
  parts : Set T
  sub : ∀ t ∈ parts, b t ≤ a
  unique : ∀ t ∈ parts, ∀ u ∈ parts, Compatible (b t) (b u) → t = u
  cover : ∀ r ≤ a, ∃ s ≤ r, ∃ t ∈ parts, s ≤ b t

namespace Block
variable {a : Q} {b : T → Q}

def DenseAt (a : Q) (b : T → Q) (P : T → Prop) :=
  ∀ r ≤ a, ∃ t, b t ≤ r ∧ P t

theorem build {P : T → Prop} (h : DenseAt a b P) :
    ∃ L : Block a b, ∀ t ∈ L.parts, P t := by
  let ok (s : Set T) := (∀ x ∈ s, b x ≤ a ∧ P x) ∧
    ∀ t ∈ s, ∀ u ∈ s, Compatible (b t) (b u) → t = u
  have mx : ∃ s, Maximal ok s := by
    refine zorn_subset {s : Set T | ok s} fun c sub chain => ⟨⋃₀ c,⟨?_,?_⟩,?_⟩
    · rintro x ⟨s,hs,hx⟩
      exact (sub hs).1 _ hx
    · rintro t ⟨s,hs,ht⟩ u ⟨r,hr,hu⟩
      rcases chain.total hs hr with l|l
      · exact (sub hr).2 _ (l ht) _ hu
      exact (sub hs).2 _ ht _ (l hu)
    exact fun _ h => subset_sUnion_of_mem h
  obtain ⟨s,m⟩ := mx
  refine ⟨⟨s,fun x h => (m.prop.1 _ h).1,m.prop.2,?_⟩,fun x h => (m.prop.1 _ h).2⟩
  intro r l
  obtain ⟨t,le,p⟩ := h _ l
  suffices ∃ u ∈ s, Compatible (b t) (b u) by
    obtain ⟨u,hu,v,w,e⟩ := this
    exact ⟨v,w.trans le,u,hu,e⟩
  by_contra! no
  have k : ok (insert t s) := by
    constructor
    · rintro x (rfl|hx)
      · exact ⟨le.trans l,p⟩
      exact m.prop.1 _ hx
    rintro x (rfl|hx) y (rfl|hy) e
    · rfl
    · exact (no _ hy e).elim
    · obtain ⟨z,u,v⟩ := e
      exact (no _ hx ⟨z,v,u⟩).elim
    exact m.prop.2 _ hx _ hy e
  have tmem := m.eq_of_le k (subset_insert t s)
  exact no t (by rw [tmem]; exact mem_insert _ _) ⟨_,le_rfl,le_rfl⟩

theorem one {t : T} (e : b t = a) : Nonempty (Block a b) :=
  ⟨⟨{t},fun x h => by rw [mem_singleton_iff.mp h,e],
    fun _ h _ l _ => (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp l).symm,
    fun r l => ⟨r,le_rfl,t,mem_singleton _,l.trans_eq e.symm⟩⟩⟩

theorem finite_cover {I : Type} (L : I → Block a b) (s : Finset I) (r : Q) (l : r ≤ a) :
    ∃ d ≤ r, ∀ i ∈ s, ∃ t ∈ (L i).parts, d ≤ b t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨r,le_rfl,by simp⟩
  | insert i s _ ih =>
    obtain ⟨q,k,o⟩ := ih
    obtain ⟨d,u,m⟩ := (L i).cover q (k.trans l)
    refine ⟨d,u.trans k,fun j h => ?_⟩
    rcases Finset.mem_insert.mp h with rfl|h
    · exact m
    obtain ⟨t,ht,v⟩ := o j h
    exact ⟨t,ht,u.trans v⟩

theorem cover_cone (L : Block a b) : cone a ≤ ⨆ x : L.parts, cone (b x.val) := by
  refine cone_le_iSup_iff.mpr fun r l => ?_
  obtain ⟨t,k,w,h,e⟩ := L.cover r l
  exact ⟨t,k,⟨w,h⟩,cone_mono e⟩

end Block

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

include M in
theorem block_small {T : Type} {a : P κ} {b : T → P κ} (L : Block a b) :
    #L.parts < κ := by
  by_contra! big
  obtain ⟨g⟩ := ((mk_ord_toType κ).le.trans big : #(Stage κ) ≤ #L.parts)
  obtain ⟨i,h⟩ := M.many_compatible (fun j => b (g j).val)
  obtain ⟨j,k,ne⟩ := (h.and (M.free i)).exists
  exact ne (g.injective (Subtype.ext (L.unique _ (g i).property _ (g j).property k).symm))

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

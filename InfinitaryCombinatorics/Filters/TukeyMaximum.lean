import InfinitaryCombinatorics.Filters.Blass
import InfinitaryCombinatorics.Bridges.PaperLib.Independent
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite

/-! Maximal Tukey type on every infinite base. Starting with a Hausdorff
independent family, force all its members into the ultrafilter and keep
every infinite subfamily unbounded in reverse inclusion. -/
namespace InfinitaryCombinatorics
open Set Cardinal Filter Invariants
universe u

namespace Invariants.Tukey
variable {P Q R I : Type u} [Preorder P] [Preorder Q] [Preorder R]

theorem prod_le [IsDirectedOrder R] (h : Tukey P R) (k : Tukey Q R) : Tukey (P × Q) R := by
  obtain ⟨f,g,h⟩ := h
  obtain ⟨a,b,k⟩ := k
  choose d hd he using fun x : P × Q => exists_ge_ge (f x.1) (a x.2)
  exact ⟨d,fun r => (g r,b r),fun x r l =>
    ⟨h _ _ ((hd x).trans l),k _ _ ((he x).trans l)⟩⟩

theorem prod_iff [IsDirectedOrder R] [Nonempty P] [Nonempty Q] :
    Tukey (P × Q) R ↔ Tukey P R ∧ Tukey Q R := by
  refine ⟨fun h => ?_,fun h => prod_le h.1 h.2⟩
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨f,g,h⟩ := h
  exact ⟨⟨fun x => f (x,q),fun r => (g r).1,fun x r e => (h (x,q) r e).1⟩,
    ⟨fun y => f (p,y),fun r => (g r).2,fun y r e => (h (p,y) r e).2⟩⟩

theorem of_finite_sections [Nonempty P] [IsDirectedOrder P] (f : P → Q)
    (h : ∀ q, {p | f p ≤ q}.Finite) : Tukey P Q := by
  have hb (s : Set P) (hs : s.Finite) : BddAbove s := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact bddAbove_empty
    | @insert x s _ _ ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hx,hab⟩ := exists_ge_ge x a
      refine ⟨b,?_⟩
      rintro y (rfl|hy)
      · exact hx
      · exact (ha hy).trans hab
  choose g hg using fun q => hb _ (h q)
  exact ⟨f,g,fun _ q h => hg q h⟩

theorem le_finset [Nonempty P] [IsDirectedOrder P] (e : #P ≤ #I) : Tukey P (Finset I) := by
  classical
  obtain ⟨f⟩ := e
  apply of_finite_sections (fun p => {f p})
  intro q
  exact (q.finite_toSet.preimage f.injective.injOn).subset fun p hp => hp (Finset.mem_singleton_self _)

end Invariants.Tukey

namespace SetIdeal
open PaperLib
variable {X : Type u} [Infinite X]

/-- Positive requirements can be enlarged before negative witnesses
are chosen. This lets two witnesses be combined by taking their union. -/
private def requirements (A : Set (Set X)) (s : Set X) : Prop :=
  ∃ p : Finset (Set X), ↑p ⊆ A ∧
    ∀ r : Finset (Set X), p ⊆ r → ↑r ⊆ A →
    ∃ q : Finset (Set X), ↑q ⊆ A ∧ Disjoint r q ∧
    ∃ z : Set X, #z < #X ∧ ∀ x, (∀ a ∈ r, x ∈ a) → (∀ a ∈ q, x ∉ a) → x ∉ z → x ∈ s

omit [Infinite X] in
private theorem seed (A : Set (Set X)) (s : Set X)
    (e : ∀ r : Finset (Set X), ↑r ⊆ A →
      ∃ q : Finset (Set X), ↑q ⊆ A ∧ Disjoint r q ∧
      ∃ z : Set X, #z < #X ∧ ∀ x, (∀ a ∈ r, x ∈ a) → (∀ a ∈ q, x ∉ a) → x ∉ z → x ∈ s) :
    requirements A s := ⟨∅,by simp,fun r _ => e r⟩

private def familyFilter (A : Set (Set X)) : Filter X where
  sets := {s | requirements A s}
  univ_sets := by
    refine seed _ _ fun r _ => ⟨∅,by simp,by simp,∅,?_,fun _ _ _ _ => trivial⟩
    simpa using (pos_iff_ne_zero.mpr (mk_ne_zero X))
  sets_of_superset := by
    rintro s t ⟨p,hp,h⟩ e
    refine ⟨p,hp,fun r l hr => ?_⟩
    obtain ⟨q,hq,d,z,hz,k⟩ := h r l hr
    exact ⟨q,hq,d,z,hz,fun x a b c => e (k x a b c)⟩
  inter_sets := by
    classical
    rintro s t ⟨p,hp,h⟩ ⟨p',hp',h'⟩
    refine ⟨p ∪ p',by rw [Finset.coe_union]; exact union_subset hp hp',fun r l hr => ?_⟩
    obtain ⟨q,hq,d,z,hz,k⟩ := h r (Finset.subset_union_left.trans l) hr
    obtain ⟨q',hq',d',z',hz',k'⟩ := h' r (Finset.subset_union_right.trans l) hr
    refine ⟨q ∪ q',by rw [Finset.coe_union]; exact union_subset hq hq',
      Finset.disjoint_union_right.mpr ⟨d,d'⟩,z ∪ z',
      (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt (Cardinal.infinite_iff.mp ‹Infinite X›) hz hz'),?_⟩
    intro x a b c
    exact ⟨k x a (fun y hy => b y (Finset.mem_union_left _ hy)) (fun e => c (Or.inl e)),
      k' x a (fun y hy => b y (Finset.mem_union_right _ hy)) (fun e => c (Or.inr e))⟩

theorem independent_uniform_extension {A : Set (Set X)} (h : IsIndependentFamily A) :
    ∃ U : Ultrafilter X, (∀ s ∈ U, #s = #X) ∧ (∀ a ∈ A, a ∈ U) ∧
      ∀ s ∈ U, {a : A | s ⊆ a.val}.Finite := by
  classical
  haveI : (familyFilter A).NeBot := by
    apply Filter.neBot_iff.mpr
    intro he
    have hem : (∅ : Set X) ∈ familyFilter A := by rw [he]; exact mem_bot
    obtain ⟨p,hp,k⟩ := show requirements A ∅ from hem
    obtain ⟨q,hq,d,z,hz,l⟩ := k p (Finset.Subset.refl _) hp
    have sub : (⋂ a ∈ p, a) ∩ (⋂ b ∈ q, bᶜ) ⊆ z := by
      rintro x ⟨a,b⟩
      by_contra hx
      exact l x (mem_iInter₂.mp a) (mem_iInter₂.mp b) hx
    exact hz.not_ge ((h p q hp hq d).ge.trans (mk_le_mk_of_subset sub))
  obtain ⟨U,hu⟩ := Ultrafilter.exists_le (familyFilter A)
  have avoid (s : Set X) (hs : s ∈ U) (e : requirements A sᶜ) : False := by
    have k : sᶜ ∈ (U : Filter X) := hu e
    obtain ⟨x,hx,hx'⟩ := Filter.nonempty_of_mem (inter_mem (show s ∈ (U : Filter X) from hs) k)
    exact hx' hx
  have small : #(∅ : Set X) < #X := by
    simpa using (pos_iff_ne_zero.mpr (mk_ne_zero X))
  refine ⟨U,fun s hs => le_antisymm (mk_set_le _) ?_,fun a ha => ?_,fun s hs => ?_⟩
  · by_contra! lt
    exact avoid s hs (seed _ _ fun r _ =>
      ⟨∅,by simp,by simp,s,lt,fun _ _ _ e => e⟩)
  · apply hu
    refine show requirements A a from ⟨{a},by simpa using ha,fun r l _ => ?_⟩
    exact ⟨∅,by simp,by simp,∅,small,fun _ e _ _ => e a (l (Finset.mem_singleton_self a))⟩
  · by_contra hi
    apply avoid s hs
    refine seed _ _ fun r _ => ?_
    have inf : {a : A | s ⊆ a.val}.Infinite := hi
    obtain ⟨a,ha,he⟩ := inf.exists_notMem_finite
      (r.finite_toSet.preimage (Subtype.val_injective (p := fun a => a ∈ A)).injOn)
    refine ⟨{a.val},by simp,Finset.disjoint_singleton_right.mpr he,∅,small,?_⟩
    exact fun _ _ b _ hx => b _ (Finset.mem_singleton_self _) (ha hx)

omit [Infinite X] in
theorem filter_le_finset (G : Filter X) :
    Tukey (OrderDual {s : Set X // s ∈ G}) (Finset (Set X)) := by
  letI : Nonempty (OrderDual {s : Set X // s ∈ G}) := ⟨⟨univ,univ_mem⟩⟩
  letI : IsDirectedOrder (OrderDual {s : Set X // s ∈ G}) :=
    ⟨fun a b => ⟨⟨a.val ∩ b.val,inter_mem a.property b.property⟩,inter_subset_left,inter_subset_right⟩⟩
  exact Tukey.le_finset (mk_set_le {s : Set X | s ∈ G})

/-- Isbell's maximum type, with the full powerset as index set. -/
theorem exists_uniform_tukey_max (X : Type u) [Infinite X] :
    ∃ U : Ultrafilter X, (∀ s ∈ U, #s = #X) ∧
      Tukey (Finset (Set X)) (OrderDual {s : Set X // s ∈ U}) ∧
      ∀ G : Filter X, FilterTukey G (U : Filter X) := by
  classical
  obtain ⟨A,hA,e⟩ := exists_isIndependentFamily_card_two_pow X
  obtain ⟨U,hu,ha,hb⟩ := independent_uniform_extension hA
  obtain ⟨f⟩ := show #(Set X) ≤ #A from (mk_set.trans e.symm).le
  let a (i : Set X) := (f i).val
  have k (p : Finset (Set X)) : (⋂ i ∈ (p : Set (Set X)), a i) ∈ (U : Filter X) :=
    (Filter.biInter_mem p.finite_toSet).mpr fun i _ => ha _ (f i).property
  have t : Tukey (Finset (Set X)) (OrderDual {s : Set X // s ∈ U}) := by
    have fin (s : Set X) (hs : s ∈ U) : {i | s ⊆ a i}.Finite :=
      (hb s hs).preimage_embedding f
    refine ⟨fun p => ⟨_,k p⟩,fun s => (fin s.val s.property).toFinset,?_⟩
    intro p s l i hi
    apply (fin s.val s.property).mem_toFinset.mpr
    exact fun x hx => mem_iInter₂.mp (l hx) i hi
  exact ⟨U,hu,t,fun G => Relational.GT.trans (filter_le_finset G) t⟩

end SetIdeal
end InfinitaryCombinatorics

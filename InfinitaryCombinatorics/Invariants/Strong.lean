import InfinitaryCombinatorics.Invariants.Relational
import InfinitaryCombinatorics.Foundations.SmallUnions

/-! Indexed strongly unbounded families. Indexing counts repetitions, which
is necessary when pushing the family through a non-injective GT map.
Cardona–Mejía, On cardinal characteristics of Yorioka ideals, §4. -/

namespace InfinitaryCombinatorics.Invariants.Relational
open Set Cardinal
universe u

variable {X Y A B I J : Type u} {R : X → Y → Prop} {S : A → B → Prop}
  {θ κ : Cardinal.{u}} {f : I → X}

/-- Every small set of responses misses some member of the family. -/
def Escapes (R : X → Y → Prop) (θ : Cardinal.{u}) (F : Set X) : Prop :=
  ∀ D : Set Y, #D < θ → ∃ x ∈ F, ∀ y ∈ D, ¬ R x y

def Strong (R : X → Y → Prop) (θ : Cardinal.{u}) (f : I → X) : Prop :=
  θ ≤ #I ∧ ∀ y, #{i | R (f i) y} < θ

/-- The test system for strong unboundedness, on the original index type. -/
def SmallMember (θ : Cardinal.{u}) (i : I) (s : {s : Set I // #s < θ}) : Prop := i ∈ s.val

theorem strong_iff_gt (hi : θ ≤ #I) :
    (∃ f : I → X, Strong R θ f) ↔ GT (SmallMember (I := I) θ) R := by
  constructor
  · rintro ⟨f,_,h⟩
    exact ⟨f,fun y => ⟨_,h y⟩,fun _ _ p => p⟩
  · rintro ⟨f,g,h⟩
    exact ⟨f,hi,fun y => (mk_le_mk_of_subset (show {i | R (f i) y} ⊆ (g y).val from
      fun i p => h i y p)).trans_lt (g y).property⟩

theorem Strong.map (hf : Strong R θ f) (p : X → A) (q : B → Y)
    (h : ∀ x b, S (p x) b → R x (q b)) : Strong S θ (p ∘ f) :=
  ⟨hf.1,fun b => (mk_le_mk_of_subset (show {i | S ((p ∘ f) i) b} ⊆
    {i | R (f i) (q b)} from fun i => h (f i) b)).trans_lt (hf.2 _)⟩

theorem GT.strong (h : GT R S) (hf : Strong R θ f) : ∃ g : I → A, Strong S θ g := by
  obtain ⟨p,q,h⟩ := h
  exact ⟨_,hf.map p q h⟩

theorem Escapes.bounds {F : Set X} (h : Escapes R θ F) (ht : 1 < θ)
    (hd : ∃ d, Dominates R d) : bounding R ≤ #F ∧ θ ≤ dominating R := by
  have hu : Unbounded R F := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,miss⟩ := h {y} (by simpa using ht)
    exact miss y rfl (hy x hx)
  refine ⟨minimumSize_le hu,le_of_not_gt fun small => ?_⟩
  obtain ⟨D,hD,e⟩ := minimumSize_attained hd
  obtain ⟨x,_,miss⟩ := h D (e.trans_lt small)
  obtain ⟨y,hy,hxy⟩ := hD x
  exact miss y hy hxy

theorem Strong.escapes (hf : Strong R θ f) (ht : θ.IsRegular) :
    Escapes R (#I) (range f) := by
  intro D hD
  let s (d : D) := {i | R (f i) d.val}
  have small : #(⋃ d, s d) < #I := by
    rcases hf.1.eq_or_lt with e | h
    · exact ((card_iUnion_lt_iff_forall_of_isRegular ht (hD.trans_eq e.symm)).mpr
        (fun d : D => hf.2 d.val)).trans_eq e
    · exact SmallUnions.uniform hD (ht.aleph0_le.trans h.le) s h (fun d => (hf.2 _).le)
  have ex : ∃ i, i ∉ ⋃ d, s d := by
    by_contra! n
    exact small.not_ge (mk_univ (α := I) ▸
      mk_le_mk_of_subset (show (univ : Set I) ⊆ ⋃ d, s d from fun i _ => n i))
  obtain ⟨i,hi⟩ := ex
  exact ⟨_,mem_range_self i,fun y hy h => hi (mem_iUnion.mpr ⟨⟨y,hy⟩,h⟩)⟩

theorem Strong.bounds (hf : Strong R θ f) (ht : θ.IsRegular)
    (hd : ∃ d, Dominates R d) : bounding R ≤ θ ∧ #I ≤ dominating R := by
  have one := one_lt_aleph0.trans_le ht.aleph0_le
  refine ⟨?_,((hf.escapes ht).bounds (one.trans_le hf.1) hd).2⟩
  obtain ⟨e⟩ := (show Nonempty (θ.ord.ToType ↪ I) from (mk_ord_toType θ).le.trans hf.1)
  have hu : Unbounded R (range (f ∘ e)) := by
    rintro ⟨y,hy⟩
    have sub : range e ⊆ {i | R (f i) y} := by
      rintro _ ⟨i,rfl⟩
      exact hy _ (mem_range_self (f := f ∘ e) i)
    have q := (mk_le_mk_of_subset sub).trans_lt (hf.2 y)
    have eq : #(range e) = θ := by
      simpa only [lift_id,mk_ord_toType] using mk_range_eq_of_injective e.injective
    exact q.ne eq
  exact (minimumSize_le hu).trans (mk_range_le.trans_eq (mk_ord_toType θ))

end InfinitaryCombinatorics.Invariants.Relational

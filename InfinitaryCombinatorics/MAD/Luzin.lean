import Mathlib.Data.Set.Card
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# Luzin families on ω₁

Hrušák, *Almost disjoint families and topology*, §3.1, Theorem 2
and Definition 2. The finite packets give the cardinal form Luzin*;
the weaker Luzin test only measures containment in a finite prefix.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal
variable {A : Set (Set ℕ)}

/-- Full separation of subfamilies, not just the asymmetric
infinite-intersection test. -/
def SeparatesAD (B C : Set (Set ℕ)) (D : Set ℕ) :=
  (∀ b ∈ B, (b \ D).Finite) ∧ ∀ c ∈ C, (c ∩ D).Finite

def InseparableAD (A : Set (Set ℕ)) :=
  ADFamily A ∧ ¬ A.Countable ∧
    ∀ B ⊆ A, ¬ B.Countable → ∀ C ⊆ A, ¬ C.Countable → ¬ ∃ D, SeparatesAD B C D

def AntiLuzin (A : Set (Set ℕ)) :=
  ADFamily A ∧ ∀ E ⊆ A, ¬ E.Countable →
    ∃ B ⊆ E, ¬ B.Countable ∧ ∃ C ⊆ E, ¬ C.Countable ∧ ∃ D, SeparatesAD B C D

namespace Luzin

abbrev Index := (ℵ₁ : Cardinal.{0}).ord.ToType

def Star (f : Index → Set ℕ) :=
  Function.Injective f ∧ ADFamily (range f) ∧
    ∀ i n, {j | j < i ∧ (f i ∩ f j).ncard < n}.Finite

def Sequence (f : Index → Set ℕ) :=
  Function.Injective f ∧ ADFamily (range f) ∧
    ∀ i (n : ℕ), {j | j < i ∧ f i ∩ f j ⊆ Iio n}.Finite

variable {f : Index → Set ℕ}

theorem Star.sequence (h : Star f) : Sequence f := by
  refine ⟨h.1,h.2.1,fun i n => ?_⟩
  apply (h.2.2 i ((Iio n).ncard+1)).subset
  exact fun _ hj => ⟨hj.1,Nat.lt_succ_of_le (ncard_le_ncard hj.2 (finite_lt_nat n))⟩

theorem initial (i : Index) : (Iio i).Countable :=
  le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (lt_ord.mp (Ordinal.typein_lt_self i)))

theorem uncountable : ¬ (univ : Set Index).Countable := by
  rw [← le_aleph0_iff_set_countable,mk_univ,mk_ord_toType]
  exact aleph0_lt_aleph_one.not_ge

private theorem packet (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ b : Set ℕ, b.Infinite ∧ b ∈ Orthogonal A ∧
      ∀ m : ℕ, {a ∈ A | (b ∩ a).ncard < m}.Finite := by
  classical
  letI : Infinite A := ha.1.to_subtype
  letI : Countable A := hc.to_subtype
  let e : ℕ ≃ A := Classical.choice inferInstance
  let s (i : ℕ) := (e i).val
  have good (i : ℕ) : (s i \ ⋃ j ∈ Iio i, (s i ∩ s j)).Infinite := by
    apply (ha.2.1 _ (e i).property).diff
    exact (finite_lt_nat i).biUnion fun j hj =>
      ha.2.2 _ (e i).property _ (e j).property fun eq =>
        (show j < i from hj).ne' (e.injective (Subtype.ext eq))
  choose p hp fin num using fun i => (good i).exists_subset_ncard_eq (i+1)
  let b := ⋃ i, p i
  have large : b.Infinite := by
    intro h
    have le := ncard_le_ncard (subset_iUnion p b.ncard) h
    rw [num] at le
    exact Nat.not_succ_le_self _ le
  have small (i) : (b ∩ s i).Finite := by
    apply ((finite_le_nat i).biUnion (fun j _ => fin j)).subset
    intro n hn
    obtain ⟨j,hj⟩ := mem_iUnion.mp hn.1
    refine mem_iUnion₂.mpr ⟨j,?_,hj⟩
    change j ≤ i
    exact le_of_not_gt fun h => (hp j hj).2 (mem_iUnion₂.mpr ⟨i,h,(hp _ hj).1,hn.2⟩)
  have onto (a : Set ℕ) (h : a ∈ A) : ∃ i, s i = a := by
    obtain ⟨i,hi⟩ := e.surjective ⟨a,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  refine ⟨b,large,?_,fun m => ?_⟩
  · intro a h
    obtain ⟨i,rfl⟩ := onto a h
    exact small i
  · apply ((finite_lt_nat m).image s).subset
    rintro a ⟨h,lt⟩
    obtain ⟨i,rfl⟩ := onto a h
    have sub : p i ⊆ b ∩ s i := fun n hn => ⟨mem_iUnion.mpr ⟨i,hn⟩,(hp i hn).1⟩
    have le := ncard_le_ncard sub (small i)
    rw [num] at le
    exact ⟨i,(Nat.le_succ i).trans_lt (le.trans_lt lt),rfl⟩

/-- Start with any countably infinite almost disjoint family. The *new*
rows form a Luzin* sequence, disjoint as a family from the seed and
almost disjoint even after adjoining the entire seed. -/
theorem over_seed (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ f, Star f ∧ Disjoint A (range f) ∧ ADFamily (A ∪ range f) := by
  classical
  have pick (B : Set (Set ℕ)) : ∃ b : Set ℕ, R0.AlmostDisjoint B → B.Countable →
      b.Infinite ∧ b ∈ Orthogonal B ∧ ∀ m : ℕ, {a ∈ B | (b ∩ a).ncard < m}.Finite := by
    by_cases h : R0.AlmostDisjoint B ∧ B.Countable
    · obtain ⟨b,hb⟩ := packet h.1 h.2
      exact ⟨b,fun _ _ => hb⟩
    exact ⟨∅,fun p q => (h ⟨p,q⟩).elim⟩
  let f : Index → Set ℕ := wellFounded_lt.fix fun i v =>
    (pick (A ∪ range (fun j : Iio i => v j.val j.property))).choose
  let B (i : Index) := A ∪ f '' Iio i
  let ok (i : Index) := ADFamily (insert (f i) (B i)) ∧ f i ∉ B i ∧
    ∀ m : ℕ, {a ∈ B i | (f i ∩ a).ncard < m}.Finite
  have step (i) : ok i := by
    refine wellFounded_lt.induction (C := ok) i ?_
    intro i ih
    have e : f i = (pick (B i)).choose := by
      have eq : f i = (pick (A ∪ range (fun j : Iio i => f j.val))).choose :=
        WellFounded.fix_eq _ _ _
      rw [show range (fun j : Iio i => f j.val) = f '' Iio i by
        ext x
        exact ⟨fun ⟨j,h⟩ => ⟨_,j.property,h⟩,fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩] at eq
      exact eq
    have had : R0.AlmostDisjoint (B i) := ⟨ha.1.mono subset_union_left,
      ad_past f ha.2 (Iio i) (fun j hj => (ih j hj).1)⟩
    have hb := (pick (B i)).choose_spec had (hc.union ((initial i).image f))
    rw [← e] at hb
    refine ⟨ad_insert_orthogonal had.2 hb.1 hb.2.1,?_,hb.2.2⟩
    exact fun h => hb.1 (by simpa only [inter_self] using hb.2.1 _ h)
  have earlier (i j) (h : i < j) : f i ≠ f j :=
    fun e => (step j).2.1 (Or.inr ⟨i,h,e⟩)
  have inj : Function.Injective f := fun i j e => le_antisymm
    (le_of_not_gt fun l => earlier _ _ l e.symm) (le_of_not_gt fun l => earlier _ _ l e)
  have ad : ADFamily (A ∪ range f) := by
    rw [← image_univ]
    exact ad_past _ ha.2 _ (fun i _ => (step i).1)
  refine ⟨f,⟨inj,ad.mono subset_union_right,fun i m => ?_⟩,?_,ad⟩
  · apply (((step i).2.2 m).preimage inj.injOn).subset
    exact fun j h => ⟨Or.inr ⟨j,h.1,rfl⟩,h.2⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ h ⟨i,rfl⟩
    exact (step i).2.1 (Or.inl h)

theorem exists_star : ∃ f, Star f := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  obtain ⟨f,h,_⟩ := over_seed ha hc
  exact ⟨f,h⟩

/-- Thin the almost-disjoint side of a purported separation to one
finite bound and overtake countably many of its indices. -/
theorem Sequence.cannot_separate (h : Sequence f) {U V : Set Index}
    (hu : ¬ U.Countable) (hv : ¬ V.Countable) {D : Set ℕ}
    (hU : ∀ i ∈ U, (f i \ D).Finite) (hV : ∀ i ∈ V, (f i ∩ D).Finite) : False := by
  let S (n : ℕ) := {j ∈ V | f j ∩ D ⊆ Iio n}
  have large : ∃ n, (S n).Infinite := by
    by_contra! hf
    apply hv
    apply (countable_iUnion (fun n => (hf n).countable)).mono
    intro j hj
    obtain ⟨m,hm⟩ := (hV _ hj).bddAbove
    exact mem_iUnion.mpr ⟨m+1,hj,fun _ h' => Nat.lt_succ_of_le (hm h')⟩
  obtain ⟨n,hn⟩ := large
  let e := hn.natEmbedding (S n)
  let g (k : ℕ) := (e k).val
  have cnt : (⋃ k, Iic (g k)).Countable := by
    refine countable_iUnion fun k => ((initial (g k)).insert (g k)).mono ?_
    intro y hy
    exact (show y ≤ g k from hy).eq_or_lt.imp_right fun l => l
  obtain ⟨i,hi,hb⟩ := not_subset.mp (show ¬ U ⊆ ⋃ k, Iic (g k) from fun sub => hu (cnt.mono sub))
  obtain ⟨m,hm⟩ := (hU _ hi).bddAbove
  have inj : Function.Injective g := fun _ _ eq => e.injective (Subtype.ext eq)
  apply infinite_range_of_injective inj
  apply (h.2.2 i (max (m+1) n)).subset
  rintro _ ⟨k,rfl⟩
  refine ⟨lt_of_not_ge (fun l => hb (mem_iUnion.mpr ⟨k,l⟩)),?_⟩
  intro x hx
  by_cases mem : x ∈ D
  · exact (show x < n from (e k).property.2 ⟨hx.2,mem⟩).trans_le (le_max_right _ _)
  exact (Nat.lt_succ_of_le (hm ⟨hx.1,mem⟩)).trans_le (le_max_left _ _)

theorem Sequence.inseparable (h : Sequence f) : InseparableAD (range f) := by
  refine ⟨h.2.1,?_,?_⟩
  · intro c
    apply uncountable
    apply (c.preimage h.1).mono
    exact fun i _ => ⟨i,rfl⟩
  · intro B hb cb C hc cc
    rintro ⟨D,hd⟩
    have unc {T : Set (Set ℕ)} (t : T ⊆ range f) (u : ¬ T.Countable) :
        ¬ (f ⁻¹' T).Countable := by
      intro e
      apply u
      rw [← image_preimage_eq_of_subset t]
      exact e.image f
    exact h.cannot_separate (unc hb cb) (unc hc cc)
      (D := D) (fun _ h => hd.1 _ h) (fun _ h => hd.2 _ h)

theorem exists_inseparable :
    ∃ A : Set (Set ℕ), #A = ℵ₁ ∧ InseparableAD A := by
  obtain ⟨f,h⟩ := exists_star
  exact ⟨range f,(mk_range_eq f h.1).trans (mk_ord_toType _),h.sequence.inseparable⟩

end Luzin

theorem InseparableAD.not_anti (h : InseparableAD A) : ¬ AntiLuzin A := by
  intro a
  obtain ⟨B,hb,u,C,hc,v,s⟩ := a.2 A Subset.rfl h.2.1
  exact h.2.2 B hb u C hc v s

end InfinitaryCombinatorics.MADTheory

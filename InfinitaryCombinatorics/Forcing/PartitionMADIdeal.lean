import InfinitaryCombinatorics.Forcing.PartitionMAD

/-!
# Ideal names over the partition order

A Boolean table has a value for every ground subset of ω. This suffices:
countable closure reads any subset, or any countable sequence of finite-set
families, on a strengthening. The quantifiers over strengthenings in the
selection tests are essential: a single ground choice for an entire cone
is not required.
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set MADTheory

abbrev IdealTable := Set ℕ → Algebra

def Pos (J : IdealTable) (p : Condition) (X : Set ℕ) : Prop := cone p ≤ (J X)ᶜ

structure Valid (J : IdealTable) (p : Condition) : Prop where
  finite : ∀ a : Set ℕ, a.Finite → cone p ≤ J a
  down : ∀ a b : Set ℕ, a ⊆ b → cone p ⊓ J b ≤ J a
  union : ∀ a b, cone p ⊓ (J a ⊓ J b) ≤ J (a ∪ b)
  proper : Pos J p univ
  mem : ∀ {q : Condition}, q ≤ p → ∀ {a}, a ∈ q.family → cone q ≤ J a

variable {J : IdealTable} {p q r : Condition} {X Y : Set ℕ}

theorem decide_at (p : Condition) (b : Algebra) : ∃ q ≤ p, cone q ≤ b ∨ cone q ≤ bᶜ := by
  obtain ⟨q,qp,k⟩ := decide_all p (fun _ : Unit => b)
  exact ⟨q,qp,k ()⟩

theorem Pos.mono (h : Pos J q X) (l : r ≤ q) : Pos J r X := (cone_mono l).trans h

theorem Pos.not_small (h : Pos J q X) : ¬ cone q ≤ J X :=
  fun s => cone_pos q (bot_unique ((le_inf s h).trans inf_compl_eq_bot.le))

theorem pos_iff : Pos J q X ↔ ∀ r ≤ q, ¬ cone r ≤ J X := by
  refine ⟨fun h _ l => (h.mono l).not_small,fun h => cone_le_of_dense fun r l => ?_⟩
  obtain ⟨s,k,e⟩ := decide_at r (J X)
  exact ⟨s,k,e.resolve_left (h s (k.trans l))⟩

theorem Valid.infinite (h : Valid J p) (l : q ≤ p) (hx : Pos J q X) : X.Infinite :=
  fun f => hx.not_small ((cone_mono l).trans (h.finite _ f))

theorem Valid.mono_almost (h : Valid J p) (l : q ≤ p) (hx : Pos J q X)
    (sub : AlmostSubset X Y) : Pos J q Y := by
  refine pos_iff.mpr (fun r k s => (hx.mono k).not_small ?_)
  have t := cone_mono (k.trans l)
  have u : cone r ≤ J ((X \ Y) ∪ Y) :=
    (le_inf t (le_inf (t.trans (h.finite _ sub)) s)).trans (h.union _ _)
  exact (le_inf t u).trans (h.down _ _ fun _ m =>
    or_iff_not_imp_right.mpr fun n => ⟨m,n⟩)

theorem Valid.minus (h : Valid J p) (l : q ≤ p) (hx : Pos J q X)
    (s : cone q ≤ J Y) : Pos J q (X \ Y) := by
  refine pos_iff.mpr (fun r k m => (hx.mono k).not_small ?_)
  have t := cone_mono (k.trans l)
  have u := (le_inf t (le_inf m ((cone_mono k).trans s))).trans (h.union _ _)
  exact (le_inf t u).trans (h.down _ _ fun _ a =>
    or_iff_not_imp_right.mpr fun n => ⟨a,n⟩)

/-- Only sets already forced small. As the cone shrinks this ideal can
grow; its positives are not in general forced positive. -/
def known (h : Valid J p) (l : q ≤ p) : SetIdeal ℕ where
  Small a := cone q ≤ J {x | a x}
  empty_small := (cone_mono l).trans (h.finite _ finite_empty)
  subset_small s sub := (le_inf (cone_mono l) s).trans (h.down _ _ (fun i => sub i))
  union_small s t := (le_inf (cone_mono l) (le_inf s t)).trans (h.union _ _)

theorem known_admissible (h : Valid J p) (l : q ≤ p) : (known h l).Admissible :=
  ⟨(h.proper.mono l).not_small,fun x => (cone_mono l).trans (h.finite _ (finite_singleton x))⟩

def PosFin (J : IdealTable) (q : Condition) (F : Set (Set ℕ)) : Prop :=
  (∀ s ∈ F, s.Finite ∧ s.Nonempty) ∧
    ∀ b, (∀ s ∈ F, (s ∩ b).Nonempty) → Pos J q b

theorem posFin_iff (h : Valid J p) (l : q ≤ p) (F : Set (Set ℕ)) :
    PosFin J q F ↔ ∀ r, ∀ k : r ≤ q, (known h (k.trans l)).FinPositive F := by
  constructor
  · refine fun a r k => ⟨a.1,fun b m => ?_⟩
    by_contra bad
    refine ((a.2 b ?_).mono k).not_small m
    intro s hs
    by_contra empty
    exact bad ⟨s,hs,disjoint_left.mpr fun i u v => empty ⟨i,u,v⟩⟩
  intro a
  refine ⟨(a q le_rfl).1,fun b hit => pos_iff.mpr fun r k m => ?_⟩
  obtain ⟨s,hs,d⟩ := (a r k).2 _ m
  obtain ⟨_,u,v⟩ := hit _ hs
  exact disjoint_left.mp d u v

def CanjarAt (J : IdealTable) (p : Condition) : Prop :=
  ∀ q ≤ p, ∀ X : ℕ → Set (Set ℕ), (∀ i, PosFin J q (X i)) →
    ∃ r ≤ q, ∃ H : ℕ → Set (Set ℕ), (∀ i, (H i).Finite ∧ H i ⊆ X i) ∧
      PosFin J r (⋃ i, H i)

def HurewiczAt (J : IdealTable) (p : Condition) : Prop :=
  ∀ q ≤ p, ∀ X : ℕ → Set (Set ℕ), (∀ i, PosFin J q (X i)) →
    ∃ r ≤ q, ∃ H : ℕ → Set (Set ℕ), (∀ i, (H i).Finite ∧ H i ⊆ X i) ∧
      ∀ D : Set ℕ, D.Infinite → PosFin J r (⋃ i ∈ D, H i)

def PPositiveAt (J : IdealTable) (p : Condition) : Prop :=
  ∀ q ≤ p, ∀ X : ℕ → Set ℕ, Antitone X → (∀ i, Pos J q (X i)) →
    ∃ r ≤ q, ∃ Y, Pos J r Y ∧ ∀ i, AlmostSubset Y (X i)

theorem HurewiczAt.canjar (h : HurewiczAt J p) : CanjarAt J p := by
  intro q l X hp
  obtain ⟨r,k,H,sel,d⟩ := h q l X hp
  exact ⟨r,k,H,sel,by simpa using d univ infinite_univ⟩

theorem Pos.singletons (hx : Pos J q X) (h : Valid J p) (l : q ≤ p) :
    PosFin J q ((fun i : ℕ => ({i} : Set ℕ)) '' X) := by
  constructor
  · rintro _ ⟨i,_,rfl⟩
    exact ⟨finite_singleton _,singleton_nonempty _⟩
  intro b cover
  refine h.mono_almost l hx (almostSubset_of_subset fun i m => ?_)
  obtain ⟨k,e,bk⟩ := cover _ (mem_image_of_mem _ m)
  exact (mem_singleton_iff.mp e) ▸ bk

theorem PosFin.flatten {H : ℕ → Set (Set ℕ)} {D : Set ℕ}
    (a : PosFin J q (⋃ i ∈ D, H i)) : Pos J q (⋃ i ∈ D, ⋃₀ H i) := by
  refine a.2 _ fun s m => ?_
  obtain ⟨i,d,t⟩ := mem_iUnion₂.mp m
  obtain ⟨k,u⟩ := (a.1 s m).2
  exact ⟨k,u,mem_iUnion₂.mpr ⟨i,d,s,t,u⟩⟩

theorem CanjarAt.pPositive (hc : CanjarAt J p) (h : Valid J p) : PPositiveAt J p := by
  intro q l A dec hx
  obtain ⟨r,k,H,sel,hp⟩ := hc q l _ (fun i => (hx i).singletons h l)
  have fin (n : ℕ) := (sel n).1.sUnion fun _ m => (hp.1 _ (mem_iUnion.mpr ⟨n,m⟩)).1
  have pos : Pos J r (⋃ n ∈ (univ : Set ℕ), ⋃₀ H n) :=
    PosFin.flatten (by simpa using hp)
  refine ⟨r,k,_,pos,fun n => ((finite_lt_nat n).biUnion fun i _ => fin i).subset ?_⟩
  rintro x ⟨m,no⟩
  obtain ⟨i,_,s,hs,hit⟩ := mem_iUnion₂.mp m
  refine mem_iUnion₂.mpr ⟨i,lt_of_not_ge fun le => no (dec le ?_),s,hs,hit⟩
  obtain ⟨y,hy,rfl⟩ := (sel i).2 hs
  exact (mem_singleton_iff.mp hit).symm ▸ hy

end InfinitaryCombinatorics.Forcing.PartitionMAD

/-!
# Simultaneous thinning at a P⁺ ideal name

BGHR, arXiv:2206.14936, Lemma 78. At each step one may need to decide
whether an intersection is positive. Keep the stronger conditions as
part of the recursion; a single positive pseudointersection is taken
only after fusion.
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set MADTheory MADTheory.RowPartition
variable {p q : Condition} {J : IdealTable} {X : Set ℕ}

/-- Almost decide an arbitrary countable list of sets. -/
theorem PPositiveAt.decide (hp : PPositiveAt J p) (h : Valid J p)
    (hq : q ≤ p) (hx : Pos J q X) (S : Set (Set ℕ)) (cs : S.Countable) :
    ∃ r ≤ q, ∃ Y ⊆ X, Pos J r Y ∧ ∀ a ∈ S, (Y ∩ a).Finite ∨ AlmostSubset Y a := by
  obtain ⟨B,hB⟩ := (cs.insert ∅).exists_eq_range (insert_nonempty _ _)
  let V := {v : Condition × Set ℕ // v.1 ≤ p ∧ Pos J v.1 v.2}
  have step (n : ℕ) (v : V) : ∃ w : V, w.val.1 ≤ v.val.1 ∧ w.val.2 ⊆ v.val.2 ∧
      (Disjoint w.val.2 (B n) ∨ w.val.2 ⊆ B n) := by
    obtain ⟨r,rr,sm | pos⟩ := decide_at v.val.1 (J (v.val.2 ∩ B n))
    · have sub := rr.trans v.property.1
      refine ⟨⟨(r,v.val.2 \ (v.val.2 ∩ B n)),sub,
        h.minus sub (v.property.2.mono rr) sm⟩,rr,diff_subset,Or.inl ?_⟩
      exact disjoint_left.mpr fun i hi hn => hi.2 ⟨hi.1,hn⟩
    exact ⟨⟨(r,v.val.2 ∩ B n),rr.trans v.property.1,pos⟩,rr,inter_subset_left,
      Or.inr inter_subset_right⟩
  choose step' down sub side using step
  let v (n : ℕ) := Nat.rec (motive := fun _ => V) ⟨(q,X),hq,hx⟩ step' n
  let f (n : ℕ) := (v n).val.1
  let A (n : ℕ) := (v n).val.2
  have af : Antitone f := antitone_nat_of_succ_le (fun n => down n (v n))
  have aa : Antitone A := antitone_nat_of_succ_le (fun n => sub n (v n))
  obtain ⟨r,hf⟩ := countablyClosed f af
  have rq : r ≤ q := hf 0
  obtain ⟨t,tr,Y,hy,ha⟩ := hp r (rq.trans hq) A aa (fun n => (v n).property.2.mono (hf n))
  refine ⟨t,tr.trans rq,Y ∩ X,inter_subset_right,h.mono_almost (tr.trans (rq.trans hq)) hy
    ((AlmostSubset.refl Y).inter (ha 0)),fun a m => ?_⟩
  obtain ⟨i,rfl⟩ := show a ∈ range B from hB ▸ mem_insert_of_mem _ m
  have hi : AlmostSubset (Y ∩ X) (A (i+1)) :=
    (almostSubset_of_subset inter_subset_left).trans (ha (i+1))
  rcases side i (v i) with d | s
  · exact Or.inl (hi.subset fun _ e => ⟨e.1,fun h' => disjoint_left.mp d h' e.2⟩)
  exact Or.inr (hi.trans (almostSubset_of_subset s))

/-- BGHR Lemma 78 for the actual ideal table and original family and
partition promises. -/
theorem PPositiveAt.thin (hp : PPositiveAt J p) (h : Valid J p)
    (hq : q ≤ p) (hx : Pos J q X) :
    ∃ r ≤ q, ∃ Y ⊆ X, Pos J r Y ∧ Y ∈ Orthogonal q.family ∧ ∀ D ∈ q.parts, Tame D Y := by
  let S := q.family ∪ ⋃ D ∈ q.parts, range D.row
  have cs : S.Countable :=
    q.count.union (q.countParts.biUnion fun D _ => countable_range D.row)
  obtain ⟨r,rq,Y,sy,hy,split⟩ := hp.decide h hq hx S cs
  refine ⟨r,rq,Y,sy,hy,fun a m => ?_,fun D m => ?_⟩
  · exact (split a (Or.inl m)).resolve_right fun e =>
      (h.mono_almost (rq.trans hq) hy e).not_small ((cone_mono rq).trans (h.mem hq m))
  by_cases hn : ∃ i, AlmostSubset Y (D.row i)
  · exact Or.inr hn
  exact Or.inl fun i => (split _ (Or.inr (mem_iUnion₂.mpr ⟨D,m,mem_range_self i⟩))).resolve_right
    (fun e => hn ⟨i,e⟩)

end InfinitaryCombinatorics.Forcing.PartitionMAD

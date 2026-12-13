import InfinitaryCombinatorics.Principles.SuslinRecursion
import InfinitaryCombinatorics.Principles.Martin

/-! Diamond at ω₁ produces a pruned splitting Suslin tree.
The only guesses used for sealing are those at limit levels. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X]

namespace SuslinConstruction
variable {L : X → Set (Set X)} {d : X → Set X} {c : X → Set (Set X) → Set X → X}

def tree (h : ∀ x, Done L d c x) : LevelTree X (Set X) where
  level := L
  rel i a j b := i < j ∧ b ∈ L j ∧ b ∩ Iio i = a
  valid := by
    rintro i a j b ⟨hl,hb,rfl⟩
    exact ⟨hl,(mem_below.mp (((h j).2.2.1 _ hb).2 _ hl)).2,hb⟩
  trans := by
    rintro i a j b k z ⟨hij,_,rfl⟩ ⟨hjk,hz,rfl⟩
    exact ⟨hij.trans hjk,hz,by rw [inter_assoc,inter_eq_self_of_subset_right
      (Iio_subset_Iio hij.le)]⟩
  pred := fun h b => ⟨_,⟨h,b,rfl⟩,fun _ e => e.2.2.symm⟩

theorem pruned (h : ∀ x, Done L d c x) : (tree h).Pruned := by
  intro i j hij a ha
  obtain ⟨b,hb,he⟩ := (h j).2.2.2.1 (i,a) (mem_below.mpr ⟨hij,ha⟩)
  exact ⟨b,hij,hb,he⟩

theorem splitting (h : ∀ x, Done L d c x) : (tree h).Splits := by
  intro i j hij hnext a ha
  have hlast : Last i j := ⟨hij,fun y hy => le_of_not_gt fun e => hy.not_ge (hnext _ e)⟩
  obtain ⟨ha',hb⟩ := (h j).2.2.2.2.1 (i,a) (mem_below.mpr ⟨hij,ha⟩) hlast
  have hs := ((h i).2.2.1 a ha).1
  refine ⟨a,insert i a,⟨hij,ha',inter_eq_self_of_subset_left hs⟩,⟨hij,hb,?_⟩,?_⟩
  · ext y
    constructor
    · exact fun e => (mem_insert_iff.mp e.1).resolve_left (show y < i from e.2).ne
    · exact fun e => ⟨mem_insert_of_mem _ e,hs e⟩
  · intro he
    have hi : i ∈ a := he.symm ▸ mem_insert i a
    exact lt_irrefl _ (hs hi)

theorem seals (h : ∀ x, Done L d c x) {S : Set X}
    (hs : S ⊆ PcfProject.StrictLimitPoints (Set.univ : Set X)) :
    (tree h).Seals d (fun p => c p.1 (L p.1) p.2) S := by
  intro x hx A _ hp b hb
  have eq : guess x (below L x) d c = A := by
    ext p
    have e (l : p.1 < x) : {s | (p.1,s) ∈ below L x} = L p.1 := by
      ext s
      simp only [mem_setOf_eq,mem_below,l,true_and]
    constructor
    · rintro ⟨hm,he⟩
      obtain ⟨l,k⟩ := mem_below.mp hm
      rw [e l] at he
      exact ⟨l,k,he⟩
    · rintro ⟨l,k,he⟩
      exact ⟨mem_below.mpr ⟨l,k⟩,by rw [e l]; exact he⟩
  have hd : Predense (below L x) (guess x (below L x) d c) := by
    rw [eq]
    intro p hm
    obtain ⟨l,k⟩ := mem_below.mp hm
    obtain ⟨q,hq,he⟩ := hp _ l _ k
    refine ⟨q,hq,?_⟩
    rcases he with e|e|e
    · have ep : p = q := e
      subst q
      exact Or.inl ⟨le_rfl,inter_eq_self_of_subset_left (((h _).2.2.1 _ k).1)⟩
    · exact Or.inl ⟨e.1.le,e.2.2⟩
    · exact Or.inr ⟨e.1.le,e.2.2⟩
  obtain ⟨q,hq,he⟩ := (h x).2.2.2.2.2 (hs hx) hd b hb
  rw [eq] at hq
  exact ⟨q,hq,hq.1,hb,he⟩

end SuslinConstruction

open SuslinConstruction

theorem DiamondOn.suslin_of_countable_initial [WellFoundedLT X] [NoMaxOrder X] [Infinite X]
    {S : Set X} (h : DiamondOn S) (hc : ℵ₀ < Order.cof X) (hr : Order.cof X = #X)
    (hi : ∀ x : X, #(Iio x) ≤ ℵ₀) :
    ∃ T : LevelTree X (Set X), T.Pruned ∧ T.Splits ∧ T.Suslin := by
  classical
  have small (x : X) : (Iio x).Countable := le_aleph0_iff_set_countable.mp (hi x)
  have hic (x : X) : #(Iic x) < Order.cof X := by
    obtain ⟨y,hy⟩ := exists_gt x
    exact ((mk_le_mk_of_subset (show Iic x ⊆ Iio y from fun _ e => lt_of_le_of_lt e hy)).trans
      (hi y)).trans_lt hc
  have hlim := PcfProject.strictLimitPoints_isClub hc.ne'
    (show IsCofinal (Set.univ : Set X) from fun x => ⟨x,mem_univ _,le_rfl⟩)
  obtain ⟨d,_,hd⟩ := h.inter_club hlim hc.ne'
  obtain ⟨e⟩ := Cardinal.eq.mp (show #(X × X) = #X from
    by rw [mk_prod,lift_id,mul_eq_self (aleph0_le_mk X)])
  have code (s : Set (Set X)) : ∃ f : Set X → X, s.Countable → InjOn f s := by
    by_cases hs : s.Countable
    · obtain ⟨a⟩ := (show Nonempty (s ↪ X) from
        (le_aleph0_iff_set_countable.mpr hs).trans (aleph0_le_mk X))
      refine ⟨fun b => if h : b ∈ s then a ⟨b,h⟩ else Classical.arbitrary X,?_⟩
      intro _ b hb t ht he
      simp only [dif_pos hb,dif_pos ht] at he
      exact congrArg Subtype.val (a.injective he)
    · exact ⟨fun _ => Classical.arbitrary X,fun h => (hs h).elim⟩
  choose f hf using code
  let c (i : X) (s : Set (Set X)) (b : Set X) := e (i,f s b)
  obtain ⟨L,hL⟩ := build small d c
  let T := tree hL
  have ht : T.IsTree := ⟨fun i => (hL i).2.1,fun i =>
    (le_aleph0_iff_set_countable.mpr (hL i).1).trans_lt (hc.trans_eq hr)⟩
  have hinj : InjOn (fun p : X × Set X => c p.1 (L p.1) p.2)
      {p : X × Set X | p.2 ∈ T.level p.1} := by
    rintro ⟨i,a⟩ ha ⟨j,b⟩ hb he
    have hpair : (i,f (L i) a) = (j,f (L j) b) := e.injective he
    obtain rfl : i = j := congrArg Prod.fst hpair
    exact Prod.ext rfl (hf _ (hL i).1 ha hb (congrArg Prod.snd hpair))
  exact ⟨T,pruned hL,splitting hL,T.suslin_of_sealing hc.ne' hic hr ht
    (splitting hL) hinj hd (seals hL inter_subset_right)⟩

theorem DiamondOn.suslin {S : Set (ℵ₁ : Cardinal.{u}).ord.ToType} (h : DiamondOn S) :
    ∃ T : LevelTree (ℵ₁ : Cardinal.{u}).ord.ToType (Set (ℵ₁ : Cardinal.{u}).ord.ToType),
      T.Pruned ∧ T.Splits ∧ T.Suslin := by
  let X := (ℵ₁ : Cardinal.{u}).ord.ToType
  have he : #X = ℵ₁ := mk_ord_toType _
  have hr : Order.cof X = ℵ₁ := by
    rw [← Ordinal.cof_type,Ordinal.type_toType,isRegular_aleph_one.cof_ord]
  letI : NoMaxOrder X := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  letI : Infinite X := aleph0_le_mk_iff.mp (aleph0_lt_aleph_one.le.trans_eq he.symm)
  apply h.suslin_of_countable_initial (aleph0_lt_aleph_one.trans_eq hr.symm) (hr.trans he.symm)
  intro x
  have hi := Cardinal.mk_Iio_lt x (by rw [he]; exact (Ordinal.type_toType _).symm)
  exact lt_aleph_one_iff.mp (hi.trans_eq he)

theorem DiamondOn.not_martin {S : Set (ℵ₁ : Cardinal.{u}).ord.ToType} (h : DiamondOn S) :
    ¬ MartinFor (ℵ₁ : Cardinal.{u}).ord.ToType
      ((ℵ₁ : Cardinal.{u}).ord.ToType × Set (ℵ₁ : Cardinal.{u}).ord.ToType) := by
  letI : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  obtain ⟨T,hp,_,hs⟩ := h.suslin
  exact fun hm => T.not_suslin_of_martin (mk_ord_toType _) hm hp hs

end InfinitaryCombinatorics

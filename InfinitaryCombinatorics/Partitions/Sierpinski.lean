import InfinitaryCombinatorics.Partitions.ErdosRado

/-! Sharpness of the pair bound. Compare binary sequences at the first
difference. No assumption about the size of the set of short sequences is needed. -/
namespace InfinitaryCombinatorics
open Cardinal Set
universe u
namespace Sierpinski

private theorem bound {I J : Type u} [LinearOrder J] (f : I → J)
    (h : #I < Order.cof J) : ∃ b, ∀ i, f i < b := by
  by_contra! hn
  have hc : IsCofinal (range f) := by
    intro x
    obtain ⟨i,hi⟩ := hn x
    exact ⟨f i,mem_range_self _,hi⟩
  exact h.not_ge ((Order.cof_le hc).trans mk_range_le)

/-- If every first change starts with the same bit, each coordinate stabilizes.
Regularity is used to pass to a common tail. -/
theorem no_long_chain {I J : Type u} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder J] [NoMaxOrder J] (hc : #I < Order.cof J)
    (f : J → I → Bool) (b : Bool)
    (h : ∀ x y, x < y → ∃ i, f x i = b ∧ f x i ≠ f y i ∧ ∀ j < i, f x j = f y j) : False := by
  classical
  have stable (i : I) : ∃ x : J, ∀ y, x ≤ y → f x i = f y i := by
    refine wellFounded_lt.induction (C := fun i => ∃ x : J, ∀ y, x ≤ y → f x i = f y i) i ?_
    intro i ih
    choose a ha using fun j : Iio i => ih j j.property
    obtain ⟨p,hp⟩ := bound a ((mk_set_le _).trans_lt hc)
    by_cases hm : ∃ x, p ≤ x ∧ f x i ≠ b
    · obtain ⟨x,hx,hb⟩ := hm
      refine ⟨x,fun y hy => ?_⟩
      rcases hy.eq_or_lt with rfl|hlt
      · rfl
      obtain ⟨j,hj,hne,he⟩ := h x y hlt
      rcases lt_trichotomy j i with hji|rfl|hij
      · let k : Iio i := ⟨j,hji⟩
        exact (hne ((ha k x ((hp k).le.trans hx)).symm.trans
          (ha k y ((hp k).le.trans (hx.trans hlt.le))))).elim
      · exact (hb hj).elim
      · exact he _ hij
    push Not at hm
    exact ⟨p,fun y hy => (hm p le_rfl).trans (hm y hy).symm⟩
  choose a ha using stable
  obtain ⟨x,hx⟩ := bound a hc
  obtain ⟨y,hy⟩ := exists_gt x
  obtain ⟨i,_,hne,_⟩ := h x y hy
  exact hne ((ha i x (hx i).le).symm.trans (ha i y ((hx i).trans hy).le))

theorem bad_coloring {I V : Type u} (hi : ℵ₀ ≤ #I) (e : V ↪ (I → Bool)) :
    ¬ PairPartition V Bool (Order.succ #I) := by
  classical
  obtain ⟨li,wi⟩ := exists_wellFoundedLT I
  obtain ⟨lv,wv⟩ := exists_wellFoundedLT V
  have ex (x y : V) : ∃ b : Bool, x < y →
      ∃ i, e x i = b ∧ e x i ≠ e y i ∧ ∀ j < i, e x j = e y j := by
    by_cases hx : x < y
    · have hn : {i | e x i ≠ e y i}.Nonempty := by
        by_contra h
        exact hx.ne (e.injective (funext fun i => not_not.mp fun h' => h ⟨i,h'⟩))
      obtain ⟨i,hd,hm⟩ := wellFounded_lt.has_min _ hn
      exact ⟨e x i,fun _ => ⟨i,rfl,hd,fun j hj => not_not.mp fun he => hm j he hj⟩⟩
    exact ⟨false,fun h => (hx h).elim⟩
  choose d hd using ex
  let c : PairColoring V Bool := ⟨fun x y => d (min x y) (max x y),
    fun x y => by simp only [min_comm x y,max_comm x y]⟩
  intro h
  obtain ⟨s,b,hs,hm⟩ := h c
  let J := (Order.succ #I).ord.ToType
  obtain ⟨t⟩ : Nonempty (J ↪o s) := Palomar.Tools.exists_ordToType_embedding_of_card_ge hs.ge
  haveI : NoMaxOrder J := ⟨Palomar.exists_gt_succOrdToType hi⟩
  have hc : #I < Order.cof J := by
    rw [show Order.cof J = _ from Ordinal.cof_toType _,(isRegular_succ hi).cof_ord]
    exact Order.lt_succ _
  refine no_long_chain hc (fun x => e (t x).val) b (fun x y hxy => ?_)
  have lt : (t x).val < (t y).val := t.strictMono hxy
  have eq : d (t x).val (t y).val = b := by
    have h := hm _ (t x).property _ (t y).property lt.ne
    simpa only [c,min_eq_left lt.le,max_eq_right lt.le] using h
  rw [← eq]
  exact hd _ _ lt

end Sierpinski

theorem Arrow.sierpinski {κ : Cardinal.{u}} (h : ℵ₀ ≤ κ) :
    ¬ Arrow (2 ^ κ) (Order.succ κ) 2 := by
  let I := κ.out
  let V := I → Bool
  have hv : #V = 2 ^ κ := by simp [V,I]
  have hi : #I = κ := mk_out _
  intro hp
  apply Sierpinski.bad_coloring (h.trans_eq hi.symm) (Function.Embedding.refl V)
  rw [hi]
  obtain ⟨d⟩ : Nonempty (Bool ↪ (2 : Cardinal.{u}).out) := lift_mk_le'.mp (by simp)
  intro c
  have hp' : PairPartition V (2 : Cardinal.{u}).out (Order.succ κ) :=
    PairPartition.embed hp (Classical.choice (Cardinal.eq.mp ((mk_out _).trans hv.symm))).toEmbedding
  obtain ⟨s,b,hs,hm⟩ := hp' (c.recolor d)
  refine ⟨s,Function.invFun d b,hs,fun x hx y hy hn => ?_⟩
  rw [← hm _ hx _ hy hn]
  exact (Function.leftInverse_invFun d.injective _).symm

end InfinitaryCombinatorics

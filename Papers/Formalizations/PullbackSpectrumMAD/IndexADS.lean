import Formalizations.PullbackSpectrumMAD.IndexTable

/-! Relating disjoint-tail index data to the usual cofinal-support ADS formulation. -/
noncomputable section
open Set Cardinal
open scoped Cardinal

namespace PullbackSpectrumMAD

/-- Cofinal countable rows in the actual initial ordinal of μ, with finite bounded
initial pieces. The latter ensures order type ω, independently of enumeration. -/
def CofinalIndexADS (μ : Cardinal.{0}) : Prop :=
  ∃ e : Quotient.out ((Order.succ μ) : Cardinal.{0}) → ℕ → μ.ord.ToType,
    TailADS e ∧ ∀ i, IsCofinal (Set.range (e i)) ∧
      ∀ t : μ.ord.ToType, (Set.range (e i) ∩ Set.Iio t).Finite

/-- Countably many disjoint copies of μ, each in its designated cofinal tail,
give an injective coordinate tag that preserves ADS disjointness and supplies
cofinality without any SCH assumption. -/
theorem cofinalIndexADS_of_indexADS {μ : Cardinal.{0}} (hμ : ℵ₀ < μ)
    (hcf : μ.ord.cof = ℵ₀) (hADS : IndexADS μ) : CofinalIndexADS μ := by
  classical
  let T := μ.ord.ToType
  let L := Quotient.out μ
  have hT : #T = μ := (Cardinal.mk_toType _).trans (Cardinal.card_ord μ)
  have hL : #L = μ := Cardinal.mk_out _
  have hcT : Order.cof T = ℵ₀ := (Ordinal.cof_toType μ.ord).trans hcf
  let : Infinite T := Cardinal.aleph0_le_mk_iff.mp (hT.symm ▸ hμ.le)
  obtain ⟨S,hS,hcardS⟩ := Order.exists_cof_eq T
  have hS0 : S.Nonempty := by
    obtain ⟨t⟩ : Nonempty T := inferInstance
    obtain ⟨s,hs,_⟩ := hS t
    exact ⟨s,hs⟩
  have hSc : S.Countable := Set.countable_coe_iff.mp
    (Cardinal.mk_le_aleph0_iff.mp (hcardS.trans_le hcT.le))
  obtain ⟨f,hf⟩ := Set.Countable.exists_surjective hS0 hSc
  let cut : ℕ → T := Nat.rec (f 0).val (fun n prev => max prev (f (n+1)).val)
  have hcut_succ : ∀ n, cut (n+1) = max (cut n) (f (n+1)).val := fun _ => rfl
  have hcut_mono : Monotone cut := monotone_nat_of_le_succ (fun n => by
    rw [hcut_succ]; exact le_max_left _ _)
  have hcut : ∀ t : T, ∃ n, t ≤ cut n := by
    intro t
    obtain ⟨s,hs,ht⟩ := hS t
    obtain ⟨n,hn⟩ := hf ⟨s,hs⟩
    have hfn : (f n).val ≤ cut n := by
      cases n with
      | zero => exact le_rfl
      | succ n => rw [hcut_succ]; exact le_max_right _ _
    have hEq : (f n).val = s := congrArg Subtype.val hn
    rw [hEq] at hfn
    exact ⟨n,ht.trans hfn⟩
  have hprod : #(ℕ × L) = μ := by
    rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_id,Cardinal.lift_id,hL]
    exact Cardinal.aleph0_mul_eq hμ.le
  obtain ⟨J⟩ := (Cardinal.le_def (ℕ × L) T).mp (hprod.trans_le hT.symm.le)
  let W : ℕ → Set T := fun n => Set.range (fun l : L => J (n,l))
  have hW : ∀ n, #(W n) = μ := by
    intro n
    exact (Cardinal.mk_range_eq _ (fun a b h => congrArg Prod.snd (J.injective h))).trans hL
  have hInitial : ∀ n, #(Set.Iio (cut n)) < μ := by
    intro n
    have htype := congrArg Ordinal.card (Ordinal.type_Iio_lt (cut n))
    rw [Ordinal.card_type] at htype
    exact htype.trans_lt (Cardinal.lt_ord.mp (Ordinal.typein_lt_self (cut n)))
  let V : ℕ → Set T := fun n => W n ∩ Set.Ici (cut n)
  have hV : ∀ n, #(V n) = μ := by
    intro n
    refine le_antisymm ((Cardinal.mk_set_le _).trans_eq hT) ?_
    by_contra hn
    have hlt : #(V n) < μ := lt_of_not_ge hn
    have hsub : W n ⊆ V n ∪ Set.Iio (cut n) := by
      intro t ht
      rcases le_or_gt (cut n) t with h | h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
    have hbound : #(W n) < μ := calc
      _ ≤ #(V n ∪ Set.Iio (cut n) : Set T) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #(V n) + #(Set.Iio (cut n)) := Cardinal.mk_union_le _ _
      _ ≤ max (max #(V n) #(Set.Iio (cut n))) ℵ₀ := Cardinal.add_le_max _ _
      _ < μ := max_lt (max_lt hlt (hInitial n)) hμ
    rw [hW] at hbound
    exact (lt_irrefl _) hbound
  have hemb : ∀ n, Nonempty (L ↪ V n) :=
    fun n => (Cardinal.le_def L (V n)).mp (hL.trans_le (hV n).symm.le)
  let emb : ∀ n, L ↪ V n := fun n => Classical.choice (hemb n)
  let q : ℕ × L → T := fun p => (emb p.1 p.2).val
  have hq : Function.Injective q := by
    intro a b h
    have ha : q a ∈ W a.1 := (emb a.1 a.2).property.1
    have hb : q b ∈ W b.1 := (emb b.1 b.2).property.1
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    have hpair : (a.1,x) = (b.1,y) := J.injective (hx.trans (h.trans hy.symm))
    have hn := congrArg Prod.fst hpair
    rcases a with ⟨na,a⟩
    rcases b with ⟨nb,b⟩
    change na = nb at hn
    subst nb
    exact Prod.ext rfl ((emb na).injective (Subtype.ext h))
  have hcut_q : ∀ n l, cut n ≤ q (n,l) := fun n l => (emb n l).property.2
  obtain ⟨e,he⟩ := hADS
  let t : Quotient.out ((Order.succ μ) : Cardinal.{0}) → ℕ → T :=
    fun i n => q (n,e i n)
  refine ⟨t,?_,?_⟩
  · constructor
    · intro i n m h
      exact congrArg Prod.fst (hq h)
    · intro X hX
      obtain ⟨N,hN⟩ := he.2 X (hX.trans_eq (hT.trans hL.symm))
      refine ⟨N,fun i j hij n m hn hm ht => ?_⟩
      exact hN i j hij n m hn hm (congrArg Prod.snd (hq ht))
  · intro i
    constructor
    · intro a
      obtain ⟨n,hn⟩ := hcut a
      exact ⟨t i n,⟨n,rfl⟩,hn.trans (hcut_q n (e i n))⟩
    · intro a
      obtain ⟨N,hN⟩ := hcut a
      apply ((Set.finite_lt_nat N).image (t i)).subset
      intro x hx
      obtain ⟨n,rfl⟩ := hx.1
      refine ⟨n,?_ ,rfl⟩
      change n < N
      exact lt_of_not_ge (fun hn =>
        (not_le_of_gt hx.2) (hN.trans ((hcut_mono hn).trans (hcut_q n (e i n)))))

theorem cofinalIndexADS_iff_indexADS {μ : Cardinal.{0}} (hμ : ℵ₀ < μ)
    (hcf : μ.ord.cof = ℵ₀) : CofinalIndexADS μ ↔ IndexADS μ := by
  constructor
  · rintro ⟨e,he,_⟩
    exact indexADS_of_types (Cardinal.mk_out _)
      ((Cardinal.mk_toType _).trans (Cardinal.card_ord μ)) he
  · exact cofinalIndexADS_of_indexADS hμ hcf

/-- A countable injective row with finite sets below every bound has exactly
ordinal order type ω as a subset of the initial ordinal. -/
theorem row_orderType_omega {T : Type} [LinearOrder T] [WellFoundedLT T]
    (e : ℕ → T) (hinj : Function.Injective e)
    (hfin : ∀ t : T, (Set.range e ∩ Set.Iio t).Finite) :
    Ordinal.type (α := Set.range e) LT.lt = Ordinal.omega0 := by
  classical
  let S : Set T := Set.range e
  let : Infinite S := (Set.infinite_range_of_injective hinj).to_subtype
  apply le_antisymm
  · by_contra hn
    have hlt : Ordinal.omega0 < Ordinal.type (α := S) LT.lt := lt_of_not_ge hn
    obtain ⟨x,hx⟩ := Ordinal.typein_surj (α := S) LT.lt hlt
    have hcard : #(Set.Iio x) = ℵ₀ := by
      have htype := congrArg Ordinal.card (Ordinal.type_Iio_lt x)
      rw [Ordinal.card_type, hx, Ordinal.card_omega0] at htype
      exact htype
    let q : Set.Iio x → (S ∩ Set.Iio x.val : Set T) := fun y =>
      ⟨y.val.val,⟨y.val.property,y.property⟩⟩
    have hq : Function.Injective q := fun a b h => Subtype.ext
      (Subtype.ext (congrArg (fun y : (S ∩ Set.Iio x.val : Set T) => y.val) h))
    have hle := Cardinal.mk_le_of_injective hq
    have hsmall : #(S ∩ Set.Iio x.val : Set T) < ℵ₀ :=
      Cardinal.mk_lt_aleph0_iff.mpr ((hfin x.val).to_subtype)
    exact (not_le_of_gt hsmall) (hcard ▸ hle)
  · rw [← Cardinal.ord_aleph0, Cardinal.ord_le, Ordinal.card_type]
    exact Cardinal.aleph0_le_mk S

/-- Both cofinality and the standard order type are available in the ADS index. -/
theorem cofinalADS_orderType {μ : Cardinal.{0}} (h : CofinalIndexADS μ) :
    ∃ e : Quotient.out ((Order.succ μ) : Cardinal.{0}) → ℕ → μ.ord.ToType,
      TailADS e ∧ ∀ i, IsCofinal (Set.range (e i)) ∧
        Ordinal.type (α := Set.range (e i)) LT.lt = Ordinal.omega0 := by
  obtain ⟨e,he,hc⟩ := h
  exact ⟨e,he,fun i => ⟨(hc i).1,row_orderType_omega (e i) (he.1 i) (hc i).2⟩⟩

end PullbackSpectrumMAD

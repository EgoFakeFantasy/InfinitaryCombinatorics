import Formalizations.CHBracket.WorldSentence
import Formalizations.CHBracket.Matching

/-!
# Initial ordinals and internal well-orderings

A proposed matching is tested on its stated rectangle. In a transitive
model of the indicated axioms its restriction is itself in the model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels


section
variable (M : Structure.{1})

set_predicate Ord_d / ord_m (a) in M :=
  ⟪Formula.satisfies_isTransitive_iff(a) ∧ ∀ b ∈ a, Formula.satisfies_isTransitive_iff(b)⟫

set_predicate Match_d / match_m (A B f) in M :=
  ⟪(∀ x ∈ A, ∃ y ∈ B, link_sat_l(f,x,y) ∧ ∀ z ∈ B, link_sat_l(f,x,z) →
      Formula.satisfies_extensionalEq_iff_eq(y,z)) ∧
    (∀ y ∈ B, ∃ x ∈ A, link_sat_l(f,x,y) ∧ ∀ z ∈ A, link_sat_l(f,z,y) →
      Formula.satisfies_extensionalEq_iff_eq(x,z))⟫

set_predicate SameSize_d / sameSize_m (A B) in M := ⟪∃ f, match_sat_l(A,B,f)⟫

set_predicate Orders_d / orders_m (U) in M :=
  ⟪∀ x ∈ U, ∃ a ∈ U, ord_sat_l(a) ∧ ∃ f ∈ U, match_sat_l(a,x,f)⟫

set_predicate Start_d / start_m (k) in M :=
  ⟪ord_sat_l(k) ∧ (∀ a ∈ k, ¬ sameSize_sat_l(a,k)) ∧
    ∃ a ∈ k, (∃ b ∈ a, b ∈ a) ∧ ∀ b ∈ a, ∃ c ∈ a, b ∈ c⟫

end

theorem transitive_iff (U : Z) : sets.TransitiveSet U ↔ U.IsTransitive :=
  ⟨fun h x hx _ => h x hx _,fun h x hx _ t => h x hx t⟩

theorem ord_iff (x : Z) : Ord_d sets x ↔ x.IsOrdinal := by
  rw [Ord_d,ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  exact and_congr (transitive_iff _) (forall_congr' fun _ =>
    imp_congr_right fun _ => transitive_iff _)

theorem match_iff (x y f : Z) : Match_d sets x y f ↔ Matching.Exact x y f := by
  simp only [Match_d,link_iff]
  rfl

theorem size_iff (x y : Z) : SameSize_d sets x y ↔ x.card = y.card := by
  have eq : Nonempty (↥x ≃ ↥y) ↔ x.card = y.card := by
    rw [← Cardinal.eq,ZFSet.cardinalMk_coe_sort,ZFSet.cardinalMk_coe_sort,lift_inj]
  rw [← eq]
  constructor
  · rintro ⟨f,m⟩
    exact ⟨((match_iff _ _ _).mp m).equiv.choose⟩
  rintro ⟨e⟩
  exact ⟨_,(match_iff _ _ _).mpr (Matching.exact_table e)⟩

theorem orders_iff (W : World) : Orders_d sets W.U ↔ W.hasWellOrders := by
  constructor
  · intro h x hx
    obtain ⟨a,u,o,f,t,m⟩ := h x hx
    obtain ⟨α,rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp ((ord_iff a).mp o)
    exact ⟨α,u,((match_iff _ _ _).mp m).chart u hx t⟩
  intro h x hx
  obtain ⟨α,t,e,p⟩ := h x hx
  exact ⟨_,t,(ord_iff _).mpr (ZFSet.isOrdinal_toZFSet α),_,p,
    (match_iff _ _ _).mpr (Matching.exact_table e)⟩

theorem initial (k : Z) : Start_d sets k ↔ ∃ κ : Cardinal.{0}, ℵ₀ < κ ∧ K κ = k := by
  constructor
  · rintro ⟨o,b,a,u,⟨x,hx,_⟩,f⟩
    obtain ⟨α,rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp ((ord_iff _).mp o)
    have e : α.card.ord = α := by
      refine le_antisymm (ord_card_le _) (le_of_not_gt fun t => ?_)
      apply b _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr t)
      rw [size_iff,Ordinal.card_toZFSet,Ordinal.card_toZFSet,card_ord]
    obtain ⟨β,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp u
    have w : ∀ n : ℕ, (n : Ordinal.{0}) < β := by
      intro n
      induction n with
      | zero =>
        obtain ⟨γ,t,_⟩ := Ordinal.mem_toZFSet_iff.mp hx
        exact bot_le.trans_lt t
      | succ n ih =>
        obtain ⟨y,m,t⟩ := f _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ih)
        obtain ⟨γ,k,rfl⟩ := Ordinal.mem_toZFSet_iff.mp m
        have s := Order.succ_le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp t)
        simpa using s.trans_lt k
    exact ⟨α.card,ord_lt_ord.mp (by
      rw [ord_aleph0,e]
      exact (Ordinal.omega0_le.mpr fun n => (w n).le).trans_lt l),congrArg Ordinal.toZFSet e⟩
  rintro ⟨κ,h,rfl⟩
  have l := ord_lt_ord.mpr h
  rw [ord_aleph0] at l
  refine ⟨(ord_iff _).mpr (ZFSet.isOrdinal_toZFSet _),?_,_,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr l,?_,?_⟩
  · intro x hx d
    obtain ⟨a,t,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    have r := (size_iff _ _).mp d
    rw [K,Ordinal.card_toZFSet,Ordinal.card_toZFSet,card_ord] at r
    exact (lt_ord.mp t).ne r
  · have z := Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos.{0}
    exact ⟨_,z,z⟩
  intro x hx
  obtain ⟨a,t,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.isSuccLimit_omega0.succ_lt t),
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ a)⟩

end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

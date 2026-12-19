import InfinitaryCombinatorics.Constructible.InnerStatement

/-! # The unrelativized sentence and the native library

Identify every infinite cardinal of the full small graph universe,
then compute its Hartogs number. This makes the entire universal
statement equivalent to the original mathlib-based predicate. -/

noncomputable section
namespace InfinitaryCombinatorics.Constructible

open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen
open InfinitaryCombinatorics.Jensen.Square

universe u v

open YesMetaZFC.Model.SmallGraph

namespace Universe
variable {θ α β : Ordinal.{u}} {κ : Cardinal.{u}}

theorem initial {a : V.{u}.Domain} (h : V.IsCardinal (pairs zf) a) :
    ∃ κ : Cardinal.{u}, a = ordinals.val κ.ord := by
  obtain ⟨α,rfl⟩ := all_ordinals h.1
  refine ⟨α.card,congrArg ordinals.val ?_⟩
  rcases (ord_card_le α).eq_or_lt with e|l
  · exact e.symm
  have lower := card_le_iff.mpr (le_of_eq (card_ord α.card))
  have upper := card_le_iff.mpr (le_of_eq (card_ord α.card).symm)
  exact (h.2 _ (ordinals.into l)
    (ZF.equinumerous_of_cardinalLessOrEqual zf (pairs zf) lower upper)).elim

theorem unique_hartogs {a b c : V.{u}.Domain}
    (x : V.IsHartogsNumber (pairs zf) a c)
    (y : V.IsHartogsNumber (pairs zf) b c) : a = b := by
  apply zf.1.eq_of_same_members
  intro i
  exact ⟨fun m => (y.2 _ (x.1.mem m)).mpr ((x.2 _ (x.1.mem m)).mp m),
    fun m => (x.2 _ (y.1.mem m)).mpr ((y.2 _ (y.1.mem m)).mp m)⟩

theorem statement_iff :
    V.{u}.SatisfiesSentence Square.statement ↔
      ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → JensenSquare κ := by
  rw [Square.statement_iff zf]
  constructor
  · exact fun h κ hk => (jensenSquare_iff κ).mpr
      (h _ _ _ ordinals.omega (ordinals.infinite hk) (hartogs κ))
  intro h w k t hw hk ht
  obtain rfl := hw.eq_l zf.1 ordinals.omega
  obtain ⟨κ,rfl⟩ := initial hk.1
  have wk := (card_le_iff.mp hk.2)
  rw [← ord_aleph0,card_ord,card_ord] at wk
  have e := unique_hartogs ht (hartogs κ)
  exact e.symm ▸ (jensenSquare_iff _).mp (h κ wk)

/-- A concrete external reading of V=L at this universe. -/
def AllConstructible : Prop := ∀ x : V.{u}.Domain, L_d x

theorem all_iff : AllConstructible.{u} ↔ V.{u}.SatisfiesSentence Axioms.vl_axiom := by
  rw [Structure.satisfiesSentence_iff]
  refine ⟨fun h f => (vl_sat_l (ZF.modelsKP zf) f).mpr h,?_⟩
  intro h
  let f := fun _ : FreeVarId => Classical.choice V.{u}.nonempty
  exact (vl_sat_l (ZF.modelsKP zf) f).mp (h f)

theorem successor_of_all (h : AllConstructible.{u}) (κ : Cardinal.{u}) :
    SuccessorInL κ.ord (Order.succ κ).ord := by
  intro β
  rw [lt_ord,Order.lt_succ_iff]
  constructor
  · intro b
    have s : #β.ToType ≤ #κ.ord.ToType := by rwa [mk_ord_toType,mk_toType]
    obtain ⟨f⟩ := s
    exact ⟨f,h _⟩
  rintro ⟨f,_⟩
  have t : #β.ToType ≤ #κ.ord.ToType := ⟨f⟩
  rwa [mk_ord_toType,mk_toType] at t

theorem jensenSquare_of_all (h : AllConstructible.{u}) (hk : ℵ₀ ≤ κ) : JensenSquare κ :=
  jensenSquare_of_successor hk (successor_of_all h κ)

end Universe

end InfinitaryCombinatorics.Constructible

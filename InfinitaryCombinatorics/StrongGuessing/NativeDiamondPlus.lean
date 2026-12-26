import InfinitaryCombinatorics.StrongGuessing.DiamondPlusInL

/-! # Unrestricted lists at the ambient successor

The unrelativized sentences quantify over every infinite native
cardinal. Under V = L the full library predicates follow. More
generally, full visibility of all subsets at the tested length is
enough to remove the restriction on the targets.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
universe u v

open YesMetaZFC.Model.SmallGraph InfinitaryCombinatorics.DoddJensen
namespace Universe
variable {θ α : Ordinal.{u}} {κ : Cardinal.{u}} {d : θ.ToType → Set (Set θ.ToType)}


theorem at_successors (P : V.{u}.Domain → Prop) (Q : Ordinal.{u} → Prop)
    (read : ∀ θ : Ordinal.{u}, [NoMaxOrder θ.ToType] → [Nonempty θ.ToType] →
      (P (ordinals.val θ) ↔ Q θ)) :
    (∀ w μ κ, V.IsOmega w → V.IsInfiniteCardinal (pairs zf) w μ →
      V.IsHartogsNumber (pairs zf) κ μ → P κ) ↔
    ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → Q (Order.succ κ).ord := by
  have succ (μ : Cardinal.{u}) (h : ℵ₀ ≤ μ) :
      P (ordinals.val (Order.succ μ).ord) ↔ Q (Order.succ μ).ord := by
    let _inst := Cardinal.noMaxOrder (h.trans (Order.lt_succ μ).le)
    let _ne : Nonempty (Order.succ μ).ord.ToType := mk_ne_zero_iff.mp (by
      rw [mk_ord_toType]
      exact (aleph0_pos.trans_le (h.trans (Order.lt_succ _).le)).ne')
    exact read _
  constructor
  · intro h μ hm
    exact (succ μ hm).mp (h _ _ _ ordinals.omega (ordinals.infinite hm) (hartogs μ))
  intro h w k t hw hk ht
  obtain rfl := hw.eq_l zf.1 ordinals.omega
  obtain ⟨μ,rfl⟩ := initial hk.1
  have wm := card_le_iff.mp hk.2
  rw [← ord_aleph0,card_ord,card_ord] at wm
  exact (unique_hartogs ht (hartogs μ)).symm ▸ (succ μ wm).mpr (h μ wm)

theorem diamondPlus_statement_iff :
    V.{u}.SatisfiesSentence DiamondPlus.statement ↔
      ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → DiamondPlusOn (univ : Set (Order.succ κ).ord.ToType) := by
  rw [DiamondPlus.statement_iff zf]
  exact at_successors _ (fun θ => DiamondPlusOn (univ : Set θ.ToType)) full_diamondPlus_iff

theorem diamondStar_statement_iff :
    V.{u}.SatisfiesSentence DiamondPlus.starStatement ↔
      ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → DiamondStarOn (univ : Set (Order.succ κ).ord.ToType) := by
  rw [DiamondPlus.starStatement_iff zf]
  exact at_successors _ (fun θ => DiamondStarOn (univ : Set θ.ToType)) full_diamondStar_iff

theorem diamondPlus_of_subsets_in_L [Nonempty θ.ToType]
    (ha : InfiniteCardinalInL α) (ht : SuccessorInL α θ)
    (all : ∀ A : Set θ.ToType, SubsetInL A) :
    DiamondPlusOn (univ : Set θ.ToType) :=
  FamilyDiamondRelative.plus (diamondPlus_in_L ha ht) all (fun _ _ h => h.le)

theorem diamondPlus_of_V_eq_L (vl : V.{u}.SatisfiesSentence Axioms.vl_axiom)
    (hk : ℵ₀ ≤ κ) : DiamondPlusOn (univ : Set (Order.succ κ).ord.ToType) := by
  let _ne : Nonempty (Order.succ κ).ord.ToType := mk_ne_zero_iff.mp (by
    rw [mk_ord_toType]
    exact (aleph0_pos.trans_le (hk.trans (Order.lt_succ _).le)).ne')
  have all := all_iff.mpr vl
  exact diamondPlus_of_subsets_in_L (.of_cardinal hk) (successor_of_all all κ) (fun _ => all _)

theorem diamondStar_of_V_eq_L (vl : V.{u}.SatisfiesSentence Axioms.vl_axiom)
    (hk : ℵ₀ ≤ κ) : DiamondStarOn (univ : Set (Order.succ κ).ord.ToType) :=
  (diamondPlus_of_V_eq_L vl hk).star

end Universe

end InfinitaryCombinatorics.Constructible

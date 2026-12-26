import InfinitaryCombinatorics.StrongGuessing.FamilyGraph

/-! # The native diamond plus and diamond star theorems in L

The length is the successor calculated by L. The family graph, all
width witnesses, target sets and witnessing clubs are constructible.
No ambient successor agreement is required.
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


def DiamondPlusInL (θ : Ordinal.{u}) : Prop :=
  FamilyDiamondRelative True SubsetInL (fun d => L_d (M := V) (familySequence d))
    (FamilySmallInL (θ := θ))

def DiamondStarInL (θ : Ordinal.{u}) : Prop :=
  FamilyDiamondRelative False SubsetInL (fun d => L_d (M := V) (familySequence d))
    (FamilySmallInL (θ := θ))

theorem graphs_in_L :
    (inner.HasFamilies (θ := θ)) = (fun d => L_d (M := V) (familySequence d)) :=
  funext fun d => propext (inner_families_iff d)

theorem widths_in_L : (inner.HasWidth (θ := θ)) = FamilySmallInL :=
  funext fun i => funext fun A => propext (inner_width_iff i A)

theorem diamondPlus_in_L_iff (θ : Ordinal.{u}) [NoMaxOrder θ.ToType] :
    DiamondPlus.Exists_d (pairs innerZF) (inner.val θ) ↔ DiamondPlusInL θ := by
  rw [inner.diamondPlus_iff,subsets_in_L,graphs_in_L,widths_in_L,DiamondPlusInL]

theorem diamondStar_in_L_iff (θ : Ordinal.{u}) [NoMaxOrder θ.ToType] :
    DiamondPlus.Star_d (pairs innerZF) (inner.val θ) ↔ DiamondStarInL θ := by
  rw [inner.diamondStar_iff,subsets_in_L,graphs_in_L,widths_in_L,DiamondStarInL]

theorem successor_regular_in_L (a : InfiniteCardinalInL α) (t : SuccessorInL α θ) :
    RegularInL θ := by
  have h := DiamondPlus.successor (js_zfc_l innerZF (zfl.2 _ .constructible)) inner.omega
    ((infinite_iff _).mpr a) ((successor_iff _ _).mpr t)
  exact ⟨inner.lt.mp h.base.wk,h.base.reg⟩

theorem at_successors_in_L (P : L.{u}.Domain → Prop) (Q : Ordinal.{u} → Prop)
    (read : ∀ θ : Ordinal.{u}, [NoMaxOrder θ.ToType] → (P (inner.val θ) ↔ Q θ)) :
    (∀ w μ κ, L.IsOmega w → L.IsInfiniteCardinal (pairs innerZF) w μ →
      L.IsHartogsNumber (pairs innerZF) κ μ → P κ) ↔
    ∀ α θ, InfiniteCardinalInL α → SuccessorInL α θ → Q θ := by
  constructor
  · intro h a t ha ht
    let _inst := inner.noMax (successor_regular_in_L ha ht).base.lim
    exact (read _).mp (h _ _ _ inner.omega ((infinite_iff _).mpr ha) ((successor_iff _ _).mpr ht))
  intro h w k t hw hk ht
  obtain rfl := hw.eq_l innerZF.1 inner.omega
  obtain ⟨a,rfl⟩ := inner_ordinals hk.1.1
  obtain ⟨b,rfl⟩ := inner_ordinals ht.1
  have u := (infinite_iff a).mp hk
  have v := (successor_iff a b).mp ht
  let _inst := inner.noMax (successor_regular_in_L u v).base.lim
  exact (read _).mpr (h a b u v)

theorem diamondPlus_statement_in_L_iff :
    V.{u}.SatisfiesSentence (Thinning.inL DiamondPlus.statement) ↔
      ∀ α θ : Ordinal.{u}, InfiniteCardinalInL α → SuccessorInL α θ → DiamondPlusInL θ := by
  rw [relativized_iff,DiamondPlus.statement_iff innerZF]
  exact at_successors_in_L _ _ diamondPlus_in_L_iff

theorem diamondStar_statement_in_L_iff :
    V.{u}.SatisfiesSentence (Thinning.inL DiamondPlus.starStatement) ↔
      ∀ α θ : Ordinal.{u}, InfiniteCardinalInL α → SuccessorInL α θ → DiamondStarInL θ := by
  rw [relativized_iff,DiamondPlus.starStatement_iff innerZF]
  exact at_successors_in_L _ _ diamondStar_in_L_iff

theorem diamondPlus_in_L (ha : InfiniteCardinalInL α) (ht : SuccessorInL α θ) :
    DiamondPlusInL θ :=
  diamondPlus_statement_in_L_iff.mp
    (FirstOrderSemantics.sound_l zf DiamondPlus.statement_in_L_derives) α θ ha ht

theorem diamondStar_in_L (ha : InfiniteCardinalInL α) (ht : SuccessorInL α θ) :
    DiamondStarInL θ :=
  diamondStar_statement_in_L_iff.mp
    (FirstOrderSemantics.sound_l zf DiamondPlus.starStatement_in_L_derives) α θ ha ht

/-- The same internal successor supports all three principles. -/
theorem square_with_diamondPlus_at_cardinal (hk : ℵ₀ ≤ κ) :
    ∃ θ : Ordinal.{u}, θ ≤ (Order.succ κ).ord ∧ SuccessorInL κ.ord θ ∧
      SquareInL κ.ord θ ∧ DiamondPlusInL θ ∧ DiamondStarInL θ := by
  obtain ⟨t,b,h,s⟩ := square_at_cardinal hk
  exact ⟨t,b,h,s,diamondPlus_in_L (.of_cardinal hk) h,diamondStar_in_L (.of_cardinal hk) h⟩

end Universe

end InfinitaryCombinatorics.Constructible

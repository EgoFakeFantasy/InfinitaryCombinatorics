import InfinitaryCombinatorics.StrongGuessing.NativeDiamondPlus

/-! # Native regular cardinals and stationary restrictions

The full universe computes cofinalities correctly. The unrestricted
universal diamond sentence consequently agrees with the library's
statement for every stationary set of every regular uncountable
native cardinal.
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


theorem full_regular_iff (hk : ℵ₀ ≤ κ) :
    V.IsRegularCardinal (pairs zf) (ordinals.val κ.ord) ↔ κ.IsRegular := by
  refine ⟨fun h => ⟨hk,?_⟩,ordinals.regular⟩
  have eq := congrArg Ordinal.card (ordinals.injective (cofinality_read h))
  rw [card_ord,card_ord] at eq
  exact eq.le

theorem diamond_statement_iff :
    V.{u}.SatisfiesSentence Diamond.statement ↔
      ∀ κ : Cardinal.{u}, ℵ₀ < κ → κ.IsRegular →
        ∀ S : Set κ.ord.ToType, Stationary S → DiamondOn S := by
  rw [Diamond.statement_iff zf]
  constructor
  · intro h κ unc reg S stat
    let _inst := Cardinal.noMaxOrder unc.le
    exact (full_diamond_iff S).mp (h _ _ _ ordinals.omega
      ⟨ordinals.cardinal _,ordinals.into (omega0_lt_ord.mpr unc)⟩
      (ordinals.regular reg) ((full_stationary_iff S).mpr stat))
  intro h w k A hw hk reg stat
  obtain rfl := hw.eq_l zf.1 ordinals.omega
  obtain ⟨κ,rfl⟩ := initial hk.1
  have unc := omega0_lt_ord.mp (ordinals.lt.mp hk.2)
  let _inst := Cardinal.noMaxOrder unc.le
  have eq := subset_row stat.1
  rw [← eq] at stat ⊢
  exact (full_diamond_iff _).mpr (h κ unc ((full_regular_iff unc.le).mp reg) _
    ((full_stationary_iff _).mp stat))

end Universe

end InfinitaryCombinatorics.Constructible


namespace InfinitaryCombinatorics
open Set
variable {X : Type*} [LinearOrder X] {S T : Set X}

/-- Restriction keeps both guesses and the original witnessing club. -/
theorem DiamondPlusOn.restrict (h : DiamondPlusOn S) (ht : Stationary T) (e : T ⊆ S) :
    DiamondPlusOn T := by
  obtain ⟨_,d,sd,t⟩ := h
  refine ⟨ht,d,sd,fun A => ?_⟩
  obtain ⟨C,c,g⟩ := t A
  exact ⟨C,c,fun i m => g i ⟨e m.1,m.2⟩⟩

end InfinitaryCombinatorics

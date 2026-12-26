import InfinitaryCombinatorics.StrongGuessing.SquareTheorem
import InfinitaryCombinatorics.StrongGuessing.NativeDiamond

/-! # Ostaszewski square under V = L

In the full small graph universe, ordinary diamond on the
successor yields the required power-set bound. The square
sequence comes from the separate Jensen derivation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible.Universe

open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.StrongGuessing
universe u
variable {κ : Cardinal.{u}}

theorem successor_power_of_diamond (hk : ℵ₀ ≤ κ)
    {S : Set (Height κ)} (d : DiamondOn S) : 2 ^ κ = Order.succ κ := by
  let _a := Cardinal.noMaxOrder (hk.trans (Order.le_succ _))
  obtain ⟨y,h⟩ := index_of_lt (ord_lt_ord.mpr (Order.lt_succ κ))
  have e : #(Iio y) = κ := (congrArg Ordinal.card h).trans (card_ord _)
  have b := d.power_bound y
  rw [← insert_Iio,mk_insert self_notMem_Iio,e,Cardinal.add_one_eq hk,height_card] at b
  exact le_antisymm b (Order.succ_le_of_lt (Cardinal.cantor κ))

theorem successor_power_of_V_eq_L (vl : V.{u}.SatisfiesSentence Axioms.vl_axiom)
    (hk : ℵ₀ ≤ κ) : 2 ^ κ = Order.succ κ := by
  have st : Stationary (univ : Set (Height κ)) := by
    intro E d
    obtain ⟨x⟩ := height_nonempty hk
    obtain ⟨y,m,_⟩ := d.isCofinal x
    exact ⟨y,mem_univ _,m⟩
  exact successor_power_of_diamond hk (diamond_of_V_eq_L vl (hk.trans_lt (Order.lt_succ κ))
    (isRegular_succ hk) st)

theorem ostaszewski_of_V_eq_L (vl : V.{u}.SatisfiesSentence Axioms.vl_axiom)
    (hk : ℵ₀ < κ) : OstaszewskiSquare κ :=
  ostaszewski_of_square hk (successor_power_of_V_eq_L vl hk.le)
    (jensenSquare_of_all (all_iff.mpr vl) hk.le)

end InfinitaryCombinatorics.Constructible.Universe

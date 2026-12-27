import MorassTwoSwitchMark

/-! # Realizing an arbitrary inclusion pattern with a fixed horizontal map

Only the first mark is restricted to the source order type. On the
second mark, every skipped index is switched to the corresponding
unused slot. Thus reading back the intersection recovers the graph of
the original embedding, including when the source is empty.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

theoremₛ SwitchMark_d.pullback (sw : SwitchMark_d m q v t) (Z : M.Models ZF)
    (ou : M.IsOrdinal u) (am : Arrow_d δ γ m) (ag : Arrow_d γ u g) (ad : Arrow_d u w d)
    (aq : Arrow_d γ w q) (ap : Arrow_d δ u p) (mul : Product_d g d q)
    (comp : Product_d m g p) (s₀ : GapSlots_d g d v) : MarkPullback_d m p t d := by
  constructor
  · intro i x j y ix ij xy
    obtain ⟨_,e,f'⟩ := comp.middle am.fn ag.fn ap.fn ix
    obtain rfl := am.eq e ij
    exact (sw _ _).mpr (.inl ⟨⟨i,e⟩,mul _ _ _ f' xy⟩)
  intro x j y xy jy
  rcases (sw _ _).mp jy with ⟨⟨i,ij⟩,h⟩|⟨_,h⟩
  · obtain ⟨_,e,f'⟩ := mul.middle ag.fn ad.fn aq.fn h
    obtain rfl := ad.inj Z ou f' xy
    exact ⟨i,comp _ _ _ ij e,ij⟩
  obtain ⟨_,_,_,e,c⟩ := (s₀ _ _).mp h
  exact (c.missed Z ad e xy).elim

theoremₛ MarkPullback_d.recover (h : MarkPullback_d m p t d) (Z : M.Models ZF)
    (od : M.IsOrdinal δ) (ap : Arrow_d δ u p)
    (ix : Rd_entry_d i x p) (xy : Rd_entry_d x y d) :
    Rd_entry_d i j m ↔ Rd_entry_d j y t := by
  refine ⟨fun ij => h.1 _ _ _ _ ix ij xy,fun jy => ?_⟩
  obtain ⟨_,e,f'⟩ := h.2 _ _ _ xy jy
  exact ap.inj Z od e ix ▸ f'

theoremₛ GapSlots_d.realize (s₀ : GapSlots_d g d v) (Z : M.Models ZF)
    (og : M.IsOrdinal γ) (ou : M.IsOrdinal u) (ow : M.IsOrdinal w)
    (am : Arrow_d δ γ m) (ag : Arrow_d γ u g) (ad : Arrow_d u w d)
    (aq : Arrow_d γ w q) (av : Fn0_d γ w v) (mul : Product_d g d q) :
    ∃ p t, Arrow_d δ u p ∧ Product_d m g p ∧ Arrow_d γ w t ∧
      SwitchMark_d m q v t ∧ MarkPullback_d m p t d := by
  obtain ⟨_,ap,c⟩ := arrow_product Z am ag
  obtain ⟨_,at',sw⟩ := switch_mark Z m aq av
  exact ⟨_,_,ap,c,sw.between.arrow Z og ow s₀ ag ad aq mul at',sw,
    sw.pullback Z ou am ag ad aq ap mul c s₀⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

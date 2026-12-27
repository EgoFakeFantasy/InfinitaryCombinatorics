import MorassTwoSwitchSquare
import MorassTwoViewSlices

/-! # A common leg for all suborders of a prescribed ordinal

The two terminal widths and the three arrows are parameters. The
auxiliary arrow is chosen before quantifying over source orders and
embeddings. The proof of this part uses only ZF.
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

set_predicate Display_d / morassTwoDisplay_m (δ γ u w m g q d v p t) in M :=
  ⟪Arrow_d(δ,u,p) ∧ Product_d(m,g,p) ∧ Arrow_d(γ,w,t) ∧
    SwitchMark_d(m,q,v,t) ∧ MarkPullback_d(m,p,t,d)⟫

set_predicate EveryEmbedding_d / morassTwoEveryEmbedding_m (γ u w g q d v) in M :=
  ⟪Arrow_d(γ,w,v) ∧ GapSlots_d(g,d,v) ∧ ∀ δ m,
    Formula.satisfies_isOrdinal_iff(δ) → Arrow_d(δ,γ,m) →
      ∃ p t, Display_d(δ,γ,u,w,m,g,q,d,v,p,t)⟫

theoremₛ MarkGaps_d.every (gap : MarkGaps_d g d) (Z : M.Models ZF)
    (og : M.IsOrdinal γ) (ou : M.IsOrdinal u) (ow : M.IsOrdinal w)
    (ag : Arrow_d γ u g) (aq : Arrow_d γ w q) (ad : Arrow_d u w d)
    (mul : Product_d g d q) : ∃ v, EveryEmbedding_d γ u w g q d v := by
  obtain ⟨v,fn,s₀⟩ := gap.slots Z ag ad ow
  have b : BetweenMarks_d q v v := fun _ _ e => Or.inr e
  exact ⟨_,b.arrow Z og ow s₀ ag ad aq mul fn,s₀,
    fun _ _ _ am => s₀.realize Z og ou ow am ag ad aq fn mul⟩

theoremₛ Display_d.unique (h : Display_d δ γ u w m g q d v p t) (Z : M.Models ZF)
    (am : Arrow_d δ γ m) (ag : Arrow_d γ u g)
    (k₀ : Display_d δ γ u w m g q d v r s) : p = r ∧ t = s := by
  constructor
  · apply h.1.ext Z k₀.1
    intro i x y e f'
    obtain ⟨_,a,b⟩ := h.2.1.middle am.fn ag.fn h.1.fn e
    exact k₀.1.eq (k₀.2.1 _ _ _ a b) f'
  apply h.2.2.1.ext Z k₀.2.2.1
  intro i x y e f'
  exact k₀.2.2.1.eq ((k₀.2.2.2.1 _ _).mpr ((h.2.2.2.1 _ _).mp e)) f'

theoremₛ Display_d.reflect (h : Display_d δ γ u w m g q d v p t) (Z : M.Models ZF)
    (od : M.IsOrdinal δ) (am : Arrow_d δ γ m) (an' : Arrow_d δ γ n)
    (ad : Arrow_d u w d) (k₀ : Display_d δ γ u w n g q d v p t) :
    m = n := by
  have entry (i j) (e : Rd_entry_d i j m) : Rd_entry_d i j n := by
    obtain ⟨_,a⟩ := h.1.get (am.fn.bound_l e).1
    obtain ⟨_,b⟩ := ad.get (h.1.fn.bound_l a).2
    exact (k₀.2.2.2.2.recover Z od k₀.1 a b).mpr ((h.2.2.2.2.recover Z od h.1 a b).mp e)
  exact am.ext Z an' (fun i j _ e f' => an'.eq (entry i j e) f')

end InfinitaryCombinatorics.Jensen.MorassTwo

import MorassTwoPairRun

/-! # Factoring a joint comparison through an intermediate site

The diagrams on labels have independent widths. Their two
factorizations pass through the same physical tower at the
intermediate index.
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

theoremₛ PairLink_d.compose (p₀ : PairLink_d B C r D U i x f z p l E V j y g w q)
    (q₀ : PairLink_d B C l E V j y g w q h F W k u d v e)
    (ok : M.IsOrdinal κ) (one : OrdinalPlan_d κ Γ B) (two : OrdinalPlan_d κ Γ C)
    (hΓ : M.mem h Γ) (rl : M.mem r l) (lh : M.mem l h)
    (mid : PairState_d (pairs Z) κ B C l E V j y g w q)
    (last : PairState_d (pairs Z) κ B C h F W k u d v e) :
    PairLink_d B C r D U i x f z p h F W k u d v e := by
  have lΓ := one.1.transitive _ hΓ _ lh
  have rΓ := one.1.transitive _ lΓ _ rl
  have keep := p₀.2.1.compose q₀.2.1 mid.1.1 (.inr p₀.1)
  refine ⟨last.1.1.ord.transitive _ q₀.1 _ p₀.1,keep,?_,?_,?_⟩
  · intro a A c
    obtain ⟨_,_,b⟩ := mid.1.1.last
    have m := mid.1.1.mono (.inr p₀.1) ((p₀.2.1.1 _ (.inl rfl) _ _).mpr c) b
    exact m.inside (ok.mem (last.1.label ok)) (q₀.2.2.1 _ _ b)
  · intro hr
    have irr := KP.mem_irrefl_d (ZF.modelsKP Z)
    rcases pred_cases Z hr lh with rfl|lr
    · exact (irr _ rl).elim
    exact (irr _ ((one.1.mem rΓ).transitive _ lr _ rl)).elim
  intro s t a b
  obtain ⟨_,_,c₀⟩ := one.rows.cell rΓ
  obtain ⟨_,_,c₁⟩ := one.rows.cell lΓ
  obtain ⟨_,_,c₂⟩ := one.rows.cell hΓ
  obtain ⟨_,_,d₀⟩ := two.rows.cell rΓ
  obtain ⟨_,_,d₁⟩ := two.rows.cell lΓ
  obtain ⟨_,_,d₂⟩ := two.rows.cell hΓ
  obtain ⟨_,a₀⟩ := one.leg lΓ rl
  obtain ⟨_,a₁⟩ := one.leg hΓ lh
  obtain ⟨_,b₀⟩ := two.leg lΓ rl
  obtain ⟨_,b₁⟩ := two.leg hΓ lh
  obtain ⟨_,_,_,src,_⟩ := mid.1.1
  obtain ⟨_,_,_,dst,_⟩ := last.1.1
  have cp := q₀.2.1.copies src
  have earlier := (p₀.2.2.2.2 _ _ a₀ b₀).copy (src.upper ok)
    src.2.2.2.2.2.1.predecessor_mem cp.1 cp.2
  exact earlier.compose (q₀.2.2.2.2 _ _ a₁ b₁) (dst.upper ok) dst.2.2.2.2.2.1.predecessor_mem
    (one.arrow lΓ c₀ c₁ a₀) (one.arrow hΓ c₁ c₂ a₁) (one.arrow hΓ c₀ c₂ a)
    (two.arrow lΓ d₀ d₁ b₀) (two.arrow hΓ d₁ d₂ b₁) (two.arrow hΓ d₀ d₂ b)
    (one.product hΓ a₀ a₁ a) (two.product hΓ b₀ b₁ b)

end InfinitaryCombinatorics.Jensen.MorassTwo

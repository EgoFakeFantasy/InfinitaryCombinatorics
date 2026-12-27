import MorassTwoSiteRun

/-! # Propagating all previous comparisons over a successor

Only the immediate comparison is chosen. Its product with each
earlier comparison already has the specified abstract graph.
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

theoremₛ SiteState_d.label (p₀ : SiteState_d (pairs Z) κ B l D U i x f)
    (ok : M.IsOrdinal κ) : M.mem x κ := by
  obtain ⟨_,_,c,l⟩ := p₀.2.2.1
  obtain ⟨_,_,t,_⟩ := p₀.1.top c
  exact ok.transitive _ t.1 _ l

theoremₛ SiteLink_d.compose (p₀ : SiteLink_d B r D U i x f l E V j y g)
    (q₀ : SiteLink_d B l E V j y g h F W k z s)
    (ok : M.IsOrdinal κ) (plan : OrdinalPlan_d κ Γ B) (hΓ : M.mem h Γ)
    (rl : M.mem r l) (lh : M.mem l h)
    (start : SiteState_d (pairs Z) κ B r D U i x f)
    (mid : SiteState_d (pairs Z) κ B l E V j y g)
    (last : SiteState_d (pairs Z) κ B h F W k z s) :
    SiteLink_d B r D U i x f h F W k z s := by
  have lΓ := plan.1.transitive _ hΓ _ lh
  have rΓ := plan.1.transitive _ lΓ _ rl
  obtain ⟨_,_,ci⟩ := plan.rows.cell rΓ
  obtain ⟨_,_,cj⟩ := plan.rows.cell lΓ
  obtain ⟨_,_,ck⟩ := plan.rows.cell hΓ
  have p := p₀.2.1.compose q₀.2.1 mid.1 (.inr p₀.1)
  refine ⟨last.1.ord.transitive _ q₀.1 _ p₀.1,p,?_,?_,?_⟩
  · intro a A c
    obtain ⟨_,_,d⟩ := mid.1.last
    have m := mid.1.mono (.inr p₀.1) ((p₀.2.1.1 _ (.inl rfl) _ _).mpr c) d
    exact m.inside (ok.mem (last.label ok)) (q₀.2.2.1 _ _ d)
  · intro hr
    have irr := KP.mem_irrefl_d (ZF.modelsKP Z)
    rcases pred_cases Z hr lh with rfl|lr
    · exact (irr _ rl).elim
    exact (irr _ ((plan.1.mem rΓ).transitive _ lr _ rl)).elim
  intro w rw₀
  obtain ⟨_,a⟩ := plan.leg lΓ rl
  obtain ⟨_,b⟩ := plan.leg hΓ lh
  obtain ⟨_,_,_,v,_⟩ := mid.1
  obtain ⟨_,_,_,d,_⟩ := last.1
  have e := v.2.2.2.2.2.1.predecessor_mem
  have copy := q₀.2.1.copies v
  have pc := (p₀.2.2.2.2 _ a).copy (v.upper ok) e copy.1 copy.2
  have mx := (start.2.2.2 _ _ ci)
  obtain ⟨_,_,c,l⟩ := start.2.2.1
  obtain ⟨_,_,src,_⟩ := start.1.top c
  have xn := (src.upper ok).low.down src.2.1.predecessor_mem l
  exact pc.compose (q₀.2.2.2.2 _ b) (d.upper ok) d.2.2.2.2.2.1.predecessor_mem
    (mx.copy (p.copies src).1 xn) (ok.mem (plan.small lΓ cj)) (ok.mem (plan.small hΓ ck))
    (plan.arrow lΓ ci cj a) (plan.arrow hΓ cj ck b) (plan.arrow hΓ ci ck rw₀)
    (plan.product hΓ a b rw₀)

end InfinitaryCombinatorics.Jensen.MorassTwo

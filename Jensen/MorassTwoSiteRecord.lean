import MorassTwoOrdinalPlan

/-! # Coding marked sites during the recursion

The abstract stage is the index of the record. Its two diagrams
are stored with a possibly much later upper stage, a proper
horizontal coordinate and the marking there.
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

set_predicate SiteCode_d / morassTwoSiteCode_m (z D U i x f) in M :=
  ⟪∃ v, kpair_sat_l(z,v,f) ∧ TrackCode_d(v,D,U,i,x)⟫

set_predicate SiteAt_d / morassTwoSiteAt_m (P h D U i x f) in M :=
  ⟪∃ z, rd_entry0_sat_l(h,z,P) ∧ SiteCode_d(z,D,U,i,x,f)⟫

theoremₛ site_code (Z : M.Models ZF) (D U i x f : M.Domain) :
    ∃ z, SiteCode_d z D U i x f := by
  obtain ⟨v,a⟩ := track_code Z D U i x
  obtain ⟨_,k⟩ := (pairs Z).total v f
  exact ⟨_,_,k,a⟩

theoremₛ SiteAt_d.eq (p₀ : SiteAt_d P h D U i x f) (q₀ : SiteAt_d P h E V j y g)
    (seq : M.IsSequenceOfLength (pairs Z) P Γ) :
    D = E ∧ U = V ∧ i = j ∧ x = y ∧ f = g := by
  obtain ⟨_,p,_,a,r⟩ := p₀
  obtain ⟨_,q,_,b,s⟩ := q₀
  obtain rfl := seq.2.1.2 _ _ _ p q
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M a b
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r.eq s
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theoremₛ SiteAt_d.index (h₀ : SiteAt_d P h D U i x f)
    (seq : M.IsSequenceOfLength (pairs Z) P Γ) : M.mem h Γ := by
  obtain ⟨_,p,_⟩ := h₀
  exact (seq.2.2 _).mpr ⟨_,p⟩

theoremₛ SiteAt_d.restrict (h₀ : SiteAt_d P h D U i x f)
    (r : M.IsRestrictionOf (pairs Z) R P Γ) (hh : M.mem h Γ) :
    SiteAt_d R h D U i x f := by
  obtain ⟨z,e,u⟩ := h₀
  exact ⟨z,(r.2 _ _).mpr ⟨hh,e⟩,u⟩

theoremₛ SiteAt_d.extend (h₀ : SiteAt_d R h D U i x f)
    (r : M.IsRestrictionOf (pairs Z) R P Γ) : SiteAt_d P h D U i x f := by
  obtain ⟨z,e,u⟩ := h₀
  exact ⟨z,((r.2 _ _).mp e).2,u⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

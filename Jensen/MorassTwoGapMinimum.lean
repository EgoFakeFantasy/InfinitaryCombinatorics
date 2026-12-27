import MorassTwoRiderFloor

/-! # Testing the direct limit on the gap paths alone

If a nonempty family had no least member, the local
floors in its upper closure would all traverse gaps.
A least such gap path gives a least member of the family.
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

namespace Transport
variable (ctx : Transport Z D θ S R)
include ctx

theoremₛ gap_below (all : ∀ p, M.mem p A → Carried_d D θ S R p)
    (none : ¬ ∃ p, M.mem p A ∧ ∀ q, M.mem q A → UnderPath_d D p q)
    (pa : M.mem p A) :
    ∃ q, GapRider_d D θ S R q ∧ AboveRider_d D A q ∧ UnderPath_d D q p := by
  obtain ⟨_,d⟩ := all _ pa
  obtain ⟨q,h,l⟩ := ctx.floor_at d pa
  obtain ⟨_,m,b⟩ := ctx.smaller all none ⟨_,h.1⟩ h.2.1
  exact ⟨q,h.gap ctx m (all _ m).path b,h.2.1,l⟩

theoremₛ gap_minimum (h : GapRiderMin_d D θ S R) : CarrierMin_d D θ S R := by
  rintro A all ⟨a,ma⟩
  apply Classical.byContradiction
  intro none
  obtain ⟨P,c⟩ := carriers_ex Z D θ S R
  obtainₛ B, read := ⟪p ∈ P | GapRider_d(D,θ,S,R,p) ∧ AboveRider_d(D,A,p)⟫
  have entry {p} (g : GapRider_d D θ S R p) (d : AboveRider_d D A p) : M.mem p B :=
    (read _).mpr ⟨(c _).mpr g.carried,g,d⟩
  obtain ⟨_,g',h',_⟩ := ctx.gap_below all none ma
  obtain ⟨p,mp,min⟩ := h B (fun _ b => ((read _).mp b).2.1) ⟨_,entry g' h'⟩
  obtain ⟨_,g,t,mt,l⟩ := (read p).mp mp
  have small (r) (mr : M.mem r A) : UnderPath_d D p r := by
    obtain ⟨_,u,v,e⟩ := ctx.gap_below all none mr
    exact (min _ (entry u v)).trans e ctx.toLimit g.carried.path u.carried.path (all _ mr).path
  obtain rfl := path_antisymm ctx.toLimit (all _ mt).path g.carried.path l (small t mt)
  exact none ⟨_,mt,small⟩

theoremₛ gap_minimum_iff : CarrierMin_d D θ S R ↔ GapRiderMin_d D θ S R :=
  ⟨CarrierMin_d.gaps,ctx.gap_minimum⟩

end Transport

end InfinitaryCombinatorics.Jensen.MorassTwo

import MorassTwoForestNext

/-! # Recording all the branches in a common pair of tables

The index relation can be sparse. The conclusion records exactly
which comparisons are required while retaining the full original
towers through their respective endpoints.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ForestTable_d / morassTwoForestTable_m (κ Γ B P E T) in M using I :=
  ⟪ProperTables_d(κ,E,T) ∧ ForestRecord_d(B,P,E,T) ∧
    (Same_d(Γ,κ) → Rooted_d(T,κ) ∧ BottomMoves_d(T,κ) ∧ ∃ J Y,
      Climb_d(κ,κ,J,Y) ∧ ∀ i x, rd_entry0_sat_l(i,x,Y) ↔ ∃ l D U f, SiteAt_d(P,l,D,U,i,x,f))⟫

theoremₛ SiteRun.endpoints (ctx : SiteRun Z κ B P κ) (base : Base Z ω κ) :
    ∃ E T, ForestTable_d (pairs Z) κ κ B P E T := by
  obtain ⟨_,clock,_⟩ := ctx.clock base.ord base.lim
  obtain rfl := clock.full rfl
  obtain ⟨E,T,v,u⟩ := clock.finish
  obtain ⟨J,Y,a⟩ := u.index
  exact ⟨E,T,v,ctx.record base.ord u.past,fun _ => ⟨u.root,u.moves,J,Y,a.climb,a.entry⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

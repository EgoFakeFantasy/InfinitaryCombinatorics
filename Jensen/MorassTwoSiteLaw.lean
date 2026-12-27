import MorassTwoSiteChoice

/-! # Realizing an ordinal plan in one tower

A proper segment is a sequence of marked sites satisfying the full
recursion rule. At length κ take the union, retaining every mark and
every comparison, and read cofinal sequences in both tables.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate InitialSite_d / morassTwoInitialSite_m (κ B Γ D U i x f) in M using I :=
  ⟪∀ e ∈ Γ, Formula.satisfies_isEmpty_iff(e) → SiteState_d(κ,B,e,D,U,i,x,f)⟫

set_predicate SiteTable_d / morassTwoSiteTable_m (κ B P E T J Y) in M using I :=
  ⟪ProperTables_d(κ,E,T) ∧ Rooted_d(T,κ) ∧ BottomMoves_d(T,κ) ∧ Shift_d(T,κ,κ,J,Y) ∧
    (∀ i x, rd_entry0_sat_l(i,x,Y) ↔ ∃ l D U f, SiteAt_d(P,l,D,U,i,x,f)) ∧
    (∀ l D U i x f, SiteAt_d(P,l,D,U,i,x,f) →
      Keeps_d(D,U,i,E,T) ∧ Pt_d(T,i,x) ∧ ∀ σ A, Cell_d(B,l,σ,A) → RowMark_d(E,x,σ,f)) ∧
    ∀ l D U i x f h F V j y g t, SiteAt_d(P,l,D,U,i,x,f) → SiteAt_d(P,h,F,V,j,y,g) →
      Map_d(B,l,h,t) → Change_d(E,T,i,x,f,j,y,g,t)⟫

set_predicate SiteLaw_d / morassTwoSiteLaw_m () in M using I :=
  ⟪∀ ω κ Γ B D U i x f, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → OrdinalPlan_d(κ,Γ,B) →
    InitialSite_d(κ,B,Γ,D,U,i,x,f) → ∃ P,
      SiteSequence_d(κ,B,D,U,i,x,f,Γ,P) ∧
      (Same_d(Γ,κ) → ∃ E T J Y, SiteTable_d(κ,B,P,E,T,J,Y))⟫

end

def siteLaw : Sentence :=
  ⟨morassTwoSiteLaw_m,morassTwoSiteLaw_m_freeClosed⟩

theoremₛ SiteRun.complete (ctx : SiteRun Z κ B P κ) (base : Base Z ω κ)
    (plan : OrdinalPlan_d κ κ B) : ∃ E T J Y, SiteTable_d (pairs Z) κ B P E T J Y := by
  obtain ⟨_,clock,_⟩ := ctx.clock base.ord base.lim
  obtain rfl := clock.full rfl
  obtain ⟨E,T,proper,u⟩ := clock.finish
  obtain ⟨J,Y,a⟩ := u.index
  exact ⟨E,T,J,Y,proper,u.root,u.moves,a.shift plan,a.entry,
    fun _ _ _ _ _ _ p => ⟨u.keeps p,u.point p,fun _ _ => u.mark p⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => u.change⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

import InfinitaryCombinatorics.Constructible.MorassTwoLimitChange
import MorassTwoForestLaw

/-! # Starting a tower with an arbitrary small ordinal marked

Begin at the one-point upper stage. Transport the empty marking along
the empty map into the requested ordinal. This produces both a genuine
marked row and the initial physical tower around it.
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

variable {Γ : M.Domain}

theoremₛ rooted_mark (base : Base Z ω κ) (bk : M.mem β κ) :
    ∃ D U i x f, TowerAt_d (pairs Z) κ D U i ∧ Rooted_d U κ ∧ Pt_d U i x ∧
      RowMark_d D x β f := by
  obtain ⟨e,D,N,U,H,zero,src⟩ := start_tower base
  have oh := src.2.2.2.2.1
  have he := src.2.2.2.2.2.1
  have eh := he.predecessor_mem
  obtain ⟨_,c⟩ := src.2.2.2.2.2.2.2.1
  have root : Rooted_d U H := by
    intro j jh a A v _
    rcases pred_cases Z he jh with rfl|je
    · exact ⟨_,zero,(src.2.2.2.2.2.2.1.1.eq eh c v).1 ▸ he⟩
    exact (zero _ je).elim
  have st := (src.upper base.ord).low
  obtain ⟨_,_,d⟩ := st.cell (st.down src.2.1.predecessor_mem eh)
  obtain ⟨_,_,_,_,_,_,_,top,keep,pt,_,mk,_⟩ := src.change base root eh (oh.mem eh)
    bk ⟨_,_,d,Arrow_d.empty zero _⟩ (Arrow_d.empty zero _)
  exact ⟨_,_,_,_,_,top,keep.1.rooted root Z oh eh base.ord,pt,mk⟩

theoremₛ ForestPlan_d.initial (plan : ForestPlan_d κ Γ B) (base : Base Z ω κ) :
    ∃ D U i x f, InitialSite_d (pairs Z) κ B Γ D U i x f := by
  by_cases ne : ∃ e, M.mem e Γ ∧ ∀ t, ¬ M.mem t e
  · obtain ⟨e,eg,zero⟩ := ne
    obtain ⟨_,_,c⟩ := plan.rows.cell eg
    obtain ⟨D,U,i,x,f,top,root,pt,mk⟩ := rooted_mark base (plan.small eg c)
    refine ⟨D,U,i,x,f,?_⟩
    intro l lg z
    have le := Z.1.eq_of_same_members l e fun t =>
      ⟨fun m => (z t m).elim,fun m => (zero t m).elim⟩
    subst l
    exact ⟨top,root,pt,fun _ _ r => (plan.rows.eq eg c r).1 ▸ mk⟩
  exact ⟨B,B,B,B,B,fun _ m z => (ne ⟨_,m,z⟩).elim⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

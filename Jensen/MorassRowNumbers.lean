import MorassKeepLabels

/-! # Ordinal coordinates of the selected rows

Collapse the selected labels in their inherited order. Widths and
positions are independent of the collapse chosen.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Numbering_d / numberingMorass_m (D h X w f) in M :=
  ⟪(∀ β, β ∈ X ↔ rd_entry0_sat_l(h,β,D)) ∧
    Formula.satisfies_isOrdinal_iff(w) ∧ Transitions.iso_sat(X,w,f)⟫

set_predicate RowWidth_d / rowWidthMorass_m (D h w) in M :=
  ⟪∃ X f, Numbering_d(D,h,X,w,f)⟫

set_predicate RankAt_d / rankAtMorass_m (D h β y) in M :=
  ⟪∃ X w f, Numbering_d(D,h,X,w,f) ∧ rd_entry0_sat_l(β,y,f)⟫

theoremₛ Numbering_d.unique (p : Numbering_d D h X w f)
    (Z : M.Models ZF) (q : Numbering_d D h Y v g) : X = Y ∧ w = v ∧ f = g := by
  have eq := Z.1.eq_of_same_members _ _ fun z => (p.1 z).trans (q.1 z).symm
  subst Y
  exact ⟨rfl,mc_map_unique_l (ZF.models_kpi_l Z) p.2.2.toMc_map_d q.2.2.toMc_map_d
    p.2.1.transitive q.2.1.transitive⟩

theoremₛ RowWidth_d.unique (p : RowWidth_d D h w) (Z : M.Models ZF)
    (q : RowWidth_d D h v) : w = v := by
  obtain ⟨_,_,g⟩ := p
  obtain ⟨_,_,k⟩ := q
  exact (g.unique Z k).2.1

theoremₛ RowWidth_d.ord (p : RowWidth_d D h w) : M.IsOrdinal w := by
  obtain ⟨_,_,g⟩ := p
  exact g.2.1

theoremₛ RankAt_d.selected (p : RankAt_d D h β y) : Rd_entry_d h β D := by
  obtain ⟨_,_,_,g,e⟩ := p
  exact (g.1 _).mp (g.2.2.function.bound_l e).1

theoremₛ RankAt_d.edge (p : RankAt_d D h β y) (Z : M.Models ZF)
    (q : Numbering_d D h X w f) : Rd_entry_d β y f := by
  obtain ⟨_,_,_,g,e⟩ := p
  obtain ⟨_,_,rfl⟩ := g.unique Z q
  exact e

theoremₛ RankAt_d.bound (p : RankAt_d D h β y) (Z : M.Models ZF)
    (q : RowWidth_d D h w) : M.mem y w := by
  obtain ⟨_,_,g⟩ := q
  exact (g.2.2.function.bound_l (p.edge Z g)).2

theoremₛ RankAt_d.ord (p : RankAt_d D h β y) : M.IsOrdinal y := by
  obtain ⟨_,_,_,g,e⟩ := p
  exact g.2.1.mem (g.2.2.function.bound_l e).2

theoremₛ RankAt_d.unique (p : RankAt_d D h β y) (Z : M.Models ZF)
    (q : RankAt_d D h β z) : y = z := by
  obtain ⟨_,_,_,g,e⟩ := p
  exact Transitions.value_unique g.2.2.function e (q.edge Z g)

theoremₛ RankAt_d.injective (p : RankAt_d D h β y) (Z : M.Models ZF)
    (q : RankAt_d D h α y) : β = α := by
  obtain ⟨_,_,_,g,e⟩ := p
  exact g.2.2.injective _ _ _ e (q.edge Z g)

theoremₛ RankAt_d.lt (p : RankAt_d D h α x) (Z : M.Models ZF)
    (q : RankAt_d D h β y) : M.mem α β ↔ M.mem x y := by
  obtain ⟨_,_,_,g,e⟩ := p
  exact g.2.2.member _ _ _ _ e (q.edge Z g)

theoremₛ RowWidth_d.at_rank (p : RowWidth_d D h w) (yw : M.mem y w) :
    ∃ β, RankAt_d D h β y := by
  obtain ⟨_,_,g⟩ := p
  obtain ⟨β,e⟩ := g.2.2.onto _ yw
  exact ⟨β,_,_,_,g,e⟩

theoremₛ RankAt_d.earlier (p : RankAt_d D h β y) (xy : M.mem x y) :
    ∃ α, M.mem α β ∧ RankAt_d D h α x := by
  obtain ⟨X,w,f,g,e⟩ := p
  have xw := g.2.1.transitive _ (g.2.2.function.bound_l e).2 _ xy
  obtain ⟨α,a⟩ := g.2.2.onto _ xw
  exact ⟨α,(g.2.2.member _ _ _ _ a e).mpr xy,X,w,f,g,a⟩

theoremₛ RowWidth_d.of_label (p : RowWidth_d D h w) (n : Rd_entry_d h β D) :
    ∃ y, RankAt_d D h β y := by
  obtain ⟨_,_,g⟩ := p
  obtain ⟨y,_,e⟩ := g.2.2.function.2.1 _ ((g.1 _).mpr n)
  exact ⟨y,_,_,_,g,e⟩

end InfinitaryCombinatorics.Jensen.Morass

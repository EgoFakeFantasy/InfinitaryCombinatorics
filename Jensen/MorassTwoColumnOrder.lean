import MorassTwoColumns

/-! # The order of a vertical direct limit

Comparison is read at any one common stage. Passing to a
later common stage preserves the strict inequality. This part does
not require uncountable cofinality or a well-order assumption.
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


set_predicate ColumnLt_d / morassTwoColumnLt_m (r s) in M :=
  ⟪∃ i u v, rd_entry0_sat_l(i,u,r) ∧ rd_entry0_sat_l(i,v,s) ∧ u ∈ v⟫

set_predicate ColumnMin_d / morassTwoColumnMin_m (D U p) in M :=
  ⟪∀ X, (∀ r ∈ X, Column_d(D,U,p,r)) → (∃ r, r ∈ X) →
    ∃ r ∈ X, ∀ s ∈ X, ¬ ColumnLt_d(s,r)⟫

namespace Along
variable (ctx : Along Z D N U V H p)
include ctx

theoremₛ ord_value (a₁ : Column_d D U p r) (t : Rd_entry_d i u r) : M.IsOrdinal u := by
  obtain ⟨_,ix,_,_,c,m⟩ := a₁.site t
  exact (ctx.low.row (ctx.inside ix) c).1.mem m

theoremₛ strict_tail (a₁ : Column_d D U p r) (a₂ : Column_d D U p s)
    (m : Rd_entry_d i u r) (n : Rd_entry_d i v s) (l : M.mem u v)
    (ij : M.mem i j) (x : Rd_entry_d j a r) (y : Rd_entry_d j b s) : M.mem a b :=
  ctx.rise_lt (ctx.forwards ij ((a₁.read m).mp x)) (ctx.forwards ij ((a₂.read n).mp y)) l

theoremₛ column_irr (a₁ : Column_d D U p r) : ¬ ColumnLt_d r r := by
  rintro ⟨_,_,_,u,v,l⟩
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (ctx.value a₁ u v ▸ l)

theoremₛ column_cmp (a₁ : Column_d D U p r) (a₂ : Column_d D U p s) :
    r = s ∨ ColumnLt_d r s ∨ ColumnLt_d s r := by
  obtain ⟨_,_,_,m,n⟩ := ctx.pair a₁ a₂
  rcases ctx.compare (a₁.site m) (a₂.site n) with rfl|l|l
  · exact .inl (a₁.ext Z a₂ m n)
  · exact .inr (.inl ⟨_,_,_,m,n,l⟩)
  exact .inr (.inr ⟨_,_,_,n,m,l⟩)

theoremₛ column_trans (a₁ : Column_d D U p r) (a₂ : Column_d D U p s)
    (a₃ : Column_d D U p t) (b₁ : ColumnLt_d r s) (b₂ : ColumnLt_d s t) :
    ColumnLt_d r t := by
  obtain ⟨_,_,_,m,n,l⟩ := b₁
  obtain ⟨_,_,_,m',n',l'⟩ := b₂
  obtain ⟨i,ih,a,b⟩ := higher Z ctx.lim (ctx.site_idx (a₂.site n)) (ctx.site_idx (a₂.site m'))
  obtain ⟨u,x⟩ := ctx.later a₁ m a ih
  obtain ⟨v,y⟩ := ctx.later a₂ n a ih
  obtain ⟨w,z⟩ := ctx.later a₃ n' b ih
  exact ⟨i,u,w,x,z,(ctx.ord_value a₃ z).transitive _ (ctx.strict_tail a₂ a₃ m' n' l' b y z)
    _ (ctx.strict_tail a₁ a₂ m n l a x y)⟩

theoremₛ test (a₁ : Column_d D U p r) (a₂ : Column_d D U p s)
    (x : Rd_entry_d i u r) (y : Rd_entry_d i v s) : ColumnLt_d r s ↔ M.mem u v := by
  refine ⟨fun l => ?_,fun t => ⟨_,_,_,x,y,t⟩⟩
  rcases ctx.compare (a₁.site x) (a₂.site y) with rfl|t|t
  · exact (ctx.column_irr a₁ ((a₁.ext Z a₂ x y).symm ▸ l)).elim
  · exact t
  exact (ctx.column_irr a₁ (ctx.column_trans a₁ a₂ a₁ l ⟨_,_,_,y,x,t⟩)).elim

end Along

end InfinitaryCombinatorics.Jensen.MorassTwo

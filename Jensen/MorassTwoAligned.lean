import MorassTwoSplitPlan

/-! # Unions of towers over one fixed diagram

The history stores actual tables rather than their isomorphism classes.
At a limit union, strict level graphs and every request on a completed
successor row are already determined before that limit.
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


structure Aligned (Z : M.Models ZF) (κ V P R H : M.Domain) : Prop
    extends TowerChain Z κ R H where
  route : ∀ i, M.mem i H → ∀ D U, Cell_d R i D U → SeenThrough_d U V i ∧ Follows_d P D U i

namespace Aligned
variable (ctx : Aligned Z κ V P R H)
include ctx

theoremₛ projects (past : KeepsPast_d R H E T) (st : Stage Z V κ)
    (sub : M.MemberSubset H κ) : Projects_d T V H := by
  refine ⟨⟨fun _ x => st.cell (sub _ x),fun _ x => st.diag.1.2 _ (sub _ x)⟩,?_,?_⟩
  · intro j jh b B u
    obtain ⟨_,_,c,_⟩ := ctx.state _ jh
    obtain ⟨_,s,p⟩ := (ctx.route _ jh _ _ c).1
    exact p.2.1 _ s.predecessor_mem _ _ (((past _ jh _ _ c).1 _ (.inl rfl) _ _).mp u)
  intro j jh i ij a A b B ci cj f
  obtain ⟨_,_,c,_⟩ := ctx.state _ jh
  obtain ⟨_,s,p⟩ := (ctx.route _ jh _ _ c).1
  have q := (past _ jh _ _ c).1.copies Z s
  have jl := s.predecessor_mem
  have il := (Le_d.pred Z s).mpr (.inr ij)
  rw [p.2.2 _ jl _ ij _ _ _ _ ((q _ il _ _).mp ci) ((q _ jl _ _).mp cj) f]
  exact ⟨fun ⟨_,r,l⟩ => ⟨_,q.leg jl r,l⟩,fun ⟨_,r,l⟩ => ⟨_,q.back.leg jl r,l⟩⟩

theoremₛ follows (past : KeepsPast_d R H E T) (ok : M.IsOrdinal κ) :
    ∀ j, M.mem j H → Follows_d P E T j := by
  intro j jh
  obtain ⟨_,_,c,t⟩ := ctx.state _ jh
  exact (ctx.route _ jh _ _ c).2.copy t ok (past _ jh _ _ c)

theoremₛ successor (base : Base Z ω κ) (st : Stage Z V κ) (plan : SplitPlan_d κ V P)
    (hk : M.mem H κ) (hj : M.SuccessorOf H j) :
    ∃ E T, TowerAt_d (pairs Z) κ E T H ∧ KeepsPast_d R H E T ∧
      SeenThrough_d T V H ∧ Follows_d P E T H := by
  have jh := hj.predecessor_mem
  obtain ⟨D,U,c,t⟩ := ctx.state _ jh
  obtain ⟨_,_,q,p,h⟩ := seen_next base st plan t (ctx.route _ jh _ _ c).1 hk hj
  refine ⟨_,_,q,?_,h⟩
  intro i ih A B v
  have ij := (Le_d.pred Z hj).mp ih
  exact (ctx.before v c ij jh).compose p t ij

theoremₛ keep_limit (past : KeepsPast_d R H E T) (cof : CofinalRows_d T H N)
    (on' : M.IsOrdinal N) (keep : Copies_d N E D) (same : Copies_d H T U) :
    KeepsPast_d R H D U := by
  intro j jh A B p
  have q := past _ jh _ _ p
  refine ⟨fun _ l _ _ => (same _ (l.inside ctx.seq.1 jh) _ _).trans (q.1 _ l _ _),?_⟩
  intro a X c
  have an' := cof.1 _ jh _ _ ((q.1 _ (.inl rfl) _ _).mpr c)
  exact fun _ l _ _ => (keep _ (l.inside on' an') _ _).trans (q.2 _ _ c _ l _ _)

end Aligned

end InfinitaryCombinatorics.Jensen.MorassTwo

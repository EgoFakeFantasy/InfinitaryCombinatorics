import MorassTwoProjectLimit

/-! # The terminal action on the actual domain

Every terminal action has a representative in the table. Only
levels, points and arrows on the source are compared. Arbitrary
entries elsewhere in a code have no role in the projection.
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


theoremₛ Vertical_d.replace_result (p : Vertical_d D a f g h) (e : Equal_d D a h t) :
    Vertical_d D a f g t :=
  ⟨fun _ _ _ l u v => e.1 _ _ l (p.1 _ _ _ l u v),
    fun _ _ _ _ _ l lab s u v => e.2.1 _ _ _ l lab (p.2.1 _ _ _ _ _ l lab s u v),
    fun _ _ _ _ _ _ _ l d s r u v => e.2.2 _ _ _ _ l d (p.2.2 _ _ _ _ _ _ _ l d s r u v)⟩

theoremₛ Terminal_d.replace (m₀ : Terminal_d D U A H θ i a m) (em : Embedding_d D a θ n)
    (e : Equal_d D a m n) : Terminal_d D U A H θ i a n := by
  obtain ⟨_,_,jh,ij,_,_,_,_,_,_,_,_,c,p,b,t,r,w,v⟩ := m₀
  exact ⟨em,_,jh,ij,_,_,_,_,_,_,_,_,c,p,b,t,r,w,v.replace_result e⟩

set_predicate Realizes_d / morassTwoRealizes_m (F U A H θ T) in M :=
  ⟪∀ i ∈ H, ∀ a B, Cell_d(U,i,a,B) →
    (∀ m, Leg_d(T,i,H,m) → Terminal_d(F,U,A,H,θ,i,a,m)) ∧
    ∀ m, Terminal_d(F,U,A,H,θ,i,a,m) → ∃ n, Leg_d(T,i,H,n) ∧ Equal_d(F,a,m,n)⟫

set_predicate ProjectedEnd_d / morassTwoProjectedEnd_m (F U V A H θ J G T) in M :=
  ⟪(∃ P, Append_d(U,H,T,θ,P)) ∧ Stages_d(F,T,G) ∧ NarrowLevels_d(T,G,J) ∧
    Projects_d(T,V,G) ∧ Realizes_d(F,U,A,H,θ,T)⟫

set_predicate ResetLift_d / morassTwoResetLift_m (D U V H θ J G R E A F T) in M :=
  ⟪InducedLimit_d(D,U,V,H,θ,R,E,A) ∧ DirectLower_d(E,θ,F) ∧ Diagram_d(F,J) ∧
    ProjectedEnd_d(F,U,V,A,H,θ,J,G,T)⟫

namespace PanelRow
variable (ctx : PanelRow Z D N U V H L θ R E A F J)
include ctx

theoremₛ realizes (bd : Space F J W K) (last : LastTable F U A H θ K P T) :
    Realizes_d F U A H θ T := by
  intro i ih a B c
  have eq := fun {m} => last.top (m := m) ctx.up.1 ih c
  refine ⟨fun _ h => (eq.mp h).2,?_⟩
  intro m t
  obtain ⟨_,mk,em,e⟩ := bd.normalize ctx.front (ctx.inside_target ih c) ctx.tj t.1
  exact ⟨_,eq.mpr ⟨mk,t.replace em e⟩,e⟩

theoremₛ projected_end (resets : ResetsAt_d V H) (bd : Space F J W K)
    (last : LastTable F U A H θ K P T) (s : M.SuccessorOf G H) (st : Stages_d F T G) :
    ProjectedEnd_d F U V A H θ J G T := by
  refine ⟨⟨P,last.add⟩,st,?_,ctx.projects resets bd last s,ctx.realizes bd last⟩
  intro j jg a B c
  rcases pred_cases Z s jg with rfl|jh
  · exact ((last.add.2 _ _).mp c).1.symm ▸ ctx.tj
  exact ctx.inside_target jh ((last.add.1 _ jh _ _).mp c)

end PanelRow

theoremₛ LimitProjection.over (ctx : LimitProjection Z D N U V H L θ)
    (h : InducedLimit_d D U V H θ R E A) (s : M.SuccessorOf J θ)
    (d : Diagram_d F J) (c : Copies_d θ E F) : PanelRow Z D N U V H L θ R E A F J :=
  ⟨⟨⟨ctx,h.1⟩,h.2.1⟩,h.2.2.1,⟨KP.successor_isOrdinal (ZF.modelsKP Z) ctx.target s,d⟩,
    s.predecessor_mem,c⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

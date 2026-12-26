import MorassTwoRealizes

/-! # Determining a terminal action by small parameters

The parameters are a later stage, an actual earlier embedding
ending there, a target coordinate and the last lower arrow. The
bounded part and the truncated map need no independent enumeration.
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


set_predicate TerminalKey_d / morassTwoTerminalKey_m (D U A θ i a j g y e m) in M :=
  ⟪∃ c B x p b t r, Cell_d(U,j,c,B) ∧ Leg_d(U,i,j,g) ∧
    Piece_d(D,U,A,θ,j,x,y,p) ∧ Embedding_d(D,a,x,b) ∧ Prolong_d(D,a,b,g) ∧
    Left_d(D,y,θ,e,t) ∧ Embedding_d(D,y,θ,t) ∧ Embedding_d(D,x,θ,r) ∧
    Vertical_d(D,x,p,t,r) ∧ Embedding_d(D,a,θ,m) ∧ Vertical_d(D,a,b,r,m)⟫

theoremₛ TerminalKey_d.arrow (h : TerminalKey_d D U A θ i a j g y e m) : Leg_d D y θ e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,l,_⟩ := h
  exact l.1

theoremₛ TerminalKey_d.old (h : TerminalKey_d D U A θ i a j g y e m) : Leg_d U i j g := by
  obtain ⟨_,_,_,_,_,_,_,_,l,_⟩ := h
  exact l

namespace SourceAtlas
variable (ctx : SourceAtlas Z D N U H A θ)
include ctx

theoremₛ key (ci : Cell_d U i a B) (m₀ : Terminal_d D U A H θ i a m) :
    ∃ j, M.mem j H ∧ ∃ g y, M.mem y θ ∧ ∃ e, TerminalKey_d D U A θ i a j g y e m := by
  obtain ⟨em,j,jh,ij,_,_,x,y,p,b,t,r,cj,piece,bd,⟨et,lt⟩,er,w,v⟩ := m₀
  have oa := ctx.data.1.ord (ctx.ord.transitive _ jh _ ij) ci
  obtain ⟨g,l,pr⟩ := bd.prolong ctx.old (ctx.bound _ jh _ _ cj) oa
  rcases lt with ⟨eq,_⟩|⟨e,left⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (eq ▸ piece.1)).elim
  exact ⟨j,jh,g,y,piece.1,e,_,_,x,p,b,t,r,cj,l,piece,bd.2.1,pr,left,et,er,w,em,v⟩

theoremₛ same_key (tn : M.mem θ N) (jh : M.mem j H) (ci : Cell_d U i a B)
    (v : TerminalKey_d D U A θ i a j g y e m)
    (w : TerminalKey_d D U A θ i a j g y e n) : Equal_d D a m n := by
  obtain ⟨_,_,x,p,b,t,r,cj,l,p₀,eb,h,z,et,er,vr,em,vm⟩ := v
  obtain ⟨_,_,x',q,b',t',r',_,_,q₀,eb',h',z',et',er',vr',en,vn⟩ := w
  obtain ⟨xx,eq⟩ := ctx.coincide jh p₀ q₀
  subst x'
  have oa := ctx.data.1.ord (ctx.ord.transitive _ jh _ l.1) ci
  obtain ⟨_,_,c,u⟩ := p₀.2.1
  have ox := (ctx.data.1.ord jh c).mem u
  have pr := h.equal_to h' eb' ((ctx.data.1.row jh cj).map ci l) eb oa
  have f : Through D x y θ r p t := ⟨ox,p₀.2.2.2,et,er,vr⟩
  have l₀ : Through D a x θ m b r := ⟨oa,eb,er,em,vm⟩
  exact l₀.congruent ⟨oa,eb',er',en,vn⟩ pr (f.congruent ⟨ox,q₀.2.2.2,et',er',vr'⟩ eq
    (z.equal z' ctx.old tn et et'))

end SourceAtlas

end InfinitaryCombinatorics.Jensen.MorassTwo

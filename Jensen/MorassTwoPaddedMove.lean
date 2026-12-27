import MorassTwoForkChoice

/-! # A freely chosen horizontal split inside an upper reset

One zero cut suffices. If an ordinary projection is already in use,
the extension has exactly its prescribed next width and projects to
the given family of maps, with neither an extra stage nor a change
to the previous codes.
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


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate PaddedMove_d / morassTwoPaddedMove_m (κ D N U H j a i s q E K T L b t) in M using I :=
  ⟪(∃ e f p m, Formula.satisfies_isEmpty_iff(e) ∧ Map_d(D,e,a,f) ∧
    rd_entry0_sat_l(e,p,f) ∧ rd_entry0_sat_l(q,p,s) ∧
    TowerStep_d(κ,D,N,U,H,j,a,e,f,E,K,T,L,b,m)) ∧ ForkChoice_d(E,i,a,b,s,q,t)⟫

end

theoremₛ Tower_d.pad_move (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (leg : Map_d D i a s) (lab : Label_d D i q) (next : M.SuccessorOf L H) :
    ∃ E K T b t, PaddedMove_d (pairs Z) κ D N U H j a i s q E K T L b t := by
  have st := (src.upper base.ord).low
  have an' := src.2.1.predecessor_mem
  obtain ⟨e,ea,zero⟩ := src.bottom base
  obtain ⟨p,qp⟩ := st.get an' leg lab
  obtain ⟨f,ef,ep⟩ := bottom_map st an' ea zero (st.bounds an' leg qp).2
  obtain ⟨E,K,T,b,m,step⟩ := src.extend base ef next
  obtain ⟨t,move⟩ := step.fork_choice src zero ep leg qp
  exact ⟨E,K,T,b,t,⟨e,f,p,m,zero,ef,ep,qp,step⟩,move⟩

namespace PaddedMove_d
variable (ctx : PaddedMove_d (pairs Z) κ D N U H j a i s q E K T L b t)
include ctx

theoremₛ tower : Tower_d (pairs Z) κ E K T L H b := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,h⟩,_⟩ := ctx
  exact h.2.2.2

theoremₛ keeps (src : Tower_d (pairs Z) κ D N U H j a) : Keeps_d D U j E T := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,h⟩,_⟩ := ctx
  exact h.keeps src

theoremₛ later : M.mem a b := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,h⟩,_⟩ := ctx
  exact h.1.1

theoremₛ match_reset (src : MatchedTower_d (pairs Z) κ D N U H j a V)
    (st : Stage Z V J) (hj : M.mem H J) (v : Cell_d V H c C)
    (zero : ∀ x, ¬ M.mem x e) (idx : SplitIndex_d V j H a e) :
    b = c ∧ MatchedTower_d (pairs Z) κ E K T L H b V := by
  obtain ⟨⟨e',_,_,_,z,_,_,_,h⟩,_⟩ := ctx
  have eq : e = e' := Z.1.eq_of_same_members _ _
    fun x => ⟨fun m => (zero x m).elim,fun m => (z x m).elim⟩
  obtain ⟨bc,proj⟩ := h.matches src st hj v (eq ▸ idx)
  exact ⟨bc,h.2.2.2,proj⟩

end PaddedMove_d

end InfinitaryCombinatorics.Jensen.MorassTwo

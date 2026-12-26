import StrongGuessRuns
import MorassSmallClub

/-! # A code answering every scheduled target in a gap

For fixed x, choose an answer above x at every coordinate
(j,t,i) and encode the entire array. The answers and their code
have a common bound below θ. At closure points for these bounds,
the same code works below the right endpoint of the gap.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate Cell_d / cellGuess_m (W G x a v) in M :=
  ⟪x ∈ v ∧ ∃ j t i T D, rd_triple0_sat_l(a,j,t,i) ∧
    Scheduled_d(W,G,j,t,T,D) ∧ rd_entry0_sat_l(i,v,T)⟫

set_predicate Replies_d / repliesGuess_m (κ Q W G x y w) in M :=
  ⟪w ∈ y ∧ ∀ j ∈ κ, ∀ t ∈ κ, ∀ T D, Scheduled_d(W,G,j,t,T,D) → ∀ i ∈ κ,
    ∃ v ∈ y, Word_d(Q,w,j,t,i,v) ∧ rd_entry0_sat_l(i,v,T) ∧ x ∈ v⟫

theoremₛ Replies_d.mono (h : Replies_d κ Q W G x y w) (s : M.MemberSubset y z) :
    Replies_d κ Q W G x z w :=
  ⟨s _ h.1,fun j a t b T D p i m => (h.2 j a t b T D p i m).imp
    fun _ k => ⟨s _ k.1,k.2⟩⟩

theoremₛ Program.word (pr : Program Z κ θ U Q W G)
    (ctx : Context Z ω κ θ) (counter : Counters Z κ θ F H δ V Q U W)
    (book : Book Z κ θ B Q) (m : M.mem x θ) :
    ∃ y, M.mem y θ ∧ ∃ w, Replies_d κ Q W G x y w := by
  let I := pairs Z
  let φ : BinarySchema 3 := {code := closedₛ cellGuess_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 3 := (⟨fun _ => W,fun _ => W⟩ : Env M 1) |>.push G |>.push x
  have read a v : φ.denote ρ a v ↔ Cell_d W G x a v := readₛ cellGuess_sat_l Z.1 ..
  have total (a) (n : M.mem a B) : ∃ v, M.mem v θ ∧ φ.denote ρ a v := by
    obtain ⟨j,jk,t,tk,i,ik,p⟩ := (book.box _).mp n
    obtain ⟨T,D,s⟩ := pr.test counter jk tk
    obtain ⟨v,l,b,h⟩ := (counter.target s).2.1 i ik x m
    exact ⟨v,l,(read _ _).mpr ⟨b,j,t,i,T,D,p,s,h⟩⟩
  obtain ⟨g,fn,pick⟩ := ZFC.uniformize_formula_l I ctx.choice φ ρ total
  obtain ⟨w,y,k,l,u⟩ := book.encode ctx fn
  refine ⟨y,k,w,l,?_⟩
  intro j jk t tk T D s i ik
  obtain ⟨a,p⟩ := triple Z j t i
  obtain ⟨v,_,e⟩ := fn.2.2 _ ((book.box a).mpr ⟨j,jk,t,tk,i,ik,p⟩)
  obtain ⟨xv,_,_,_,_,_,q,b,h⟩ := (read _ _).mp (pick a v e)
  obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l p q
  obtain ⟨rfl,rfl⟩ := pr.fixed counter s b
  have v' := u _ _ _ _ _ p e
  exact ⟨v,v'.1,v'.2,h,xv⟩

theoremₛ Program.closure (pr : Program Z κ θ U Q W G)
    (ctx : Context Z ω κ θ) (counter : Counters Z κ θ F H δ V Q U W)
    (book : Book Z κ θ B Q) :
    ∃ E, Oc_club_d θ E ∧ ∀ y, M.mem y E → ∀ x, M.mem x y →
      ∃ w, Replies_d κ Q W G x y w := by
  let I := pairs Z
  obtainₛ R, _rel, read := ⟪x, y ∈ θ | ∃ w, Replies_d(κ,Q,W,G,x,y,w)⟫ using I
  obtain ⟨E,e,k⟩ := ctx.top.closure_points read (fun _ m => pr.word ctx counter book m)
  refine ⟨E,e,?_⟩
  intro y n x l
  obtain ⟨v,b,w,h⟩ := (k y n).2.2 x l
  exact ⟨w,h.mono ((ctx.ht.1.mem (e.1.1 y n)).transitive _ b)⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing

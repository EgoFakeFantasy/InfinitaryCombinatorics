import StrongGuessOfferTrace

/-! # The internal graph of a shifted row -/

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


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Moved_d / movedGuess_m (P z C D V) in M using I :=
  ⟪∃ τ r f, Or_subset_rank_d(D,τ,r) ∧
    Formula.satisfies_isFunctionFromTo_iff(f,D,z) ∧ Formula.satisfies_isRange_iff(V,f) ∧
    ∀ x u, rd_entry0_sat_l(x,u,f) → Move_d(P,C,D,r,x,u)⟫

theoremₛ moved_exists (Z : M.Models ZF) (P : M.Domain) (o : M.IsOrdinal z)
    (cz : M.MemberSubset C z) (dz : M.MemberSubset D z) :
    ∃ V, Moved_d (pairs Z) P z C D V := by
  let I := pairs Z
  obtain ⟨τ,r,k⟩ := or_subset_rank_l I Z o dz
  obtainₛ f, fn, graph := ⟪x ∈ D ↦ u ∈ z | Move_d(P,C,D,r,x,u)⟫ using I
  case total => exact fun x _ => move_exists Z P D r x o cz
  case unique => exact fun _ _ _ _ m n => m.unique Z n o cz
  case bound => exact fun _ _ m h => h.bound o cz (dz _ m)
  obtainₛ V, ran := ⟪ranₛ(f)⟫ using I
  exact ⟨V,τ,r,f,k,fn,ran,fun x u e => ((graph x u).mp e).2⟩

namespace Moved_d

theoremₛ bound (Z : M.Models ZF) (h : Moved_d (pairs Z) P z C D V) :
    M.MemberSubset V z := by
  obtain ⟨_,_,_,_,fn,ran,_⟩ := h
  intro u m
  obtain ⟨_,e⟩ := (ran _).mp m
  exact fn.output_mem_of_pairMember e

theoremₛ unique (Z : M.Models ZF) (h : Moved_d (pairs Z) P z C D V)
    (g : Moved_d (pairs Z) P z C D W) (o : M.IsOrdinal z)
    (cz : M.MemberSubset C z) (dz : M.MemberSubset D z) : V = W := by
  obtain ⟨_,_,_,p,fn,ran,m⟩ := h
  obtain ⟨_,_,_,q,gn,range,n⟩ := g
  obtain ⟨rfl,rfl⟩ := rank_unique Z o dz p q
  apply Z.1.eq_of_same_members
  intro u
  constructor
  · intro t
    obtain ⟨x,e⟩ := (ran _).mp t
    obtain ⟨v,_,a⟩ := gn.2.2 _ (fn.input_mem_of_pairMember e)
    obtain rfl := (m _ _ e).unique Z (n _ _ a) o cz
    exact (range _).mpr ⟨x,a⟩
  intro t
  obtain ⟨x,e⟩ := (range _).mp t
  obtain ⟨v,_,a⟩ := fn.2.2 _ (gn.input_mem_of_pairMember e)
  obtain rfl := (m _ _ a).unique Z (n _ _ e) o cz
  exact (ran _).mpr ⟨x,a⟩

theoremₛ shift (Z : M.Models ZF) (h : Moved_d (pairs Z) P z C D V)
    (o : M.IsOrdinal z) (cz : M.MemberSubset C z) (club : Oc_club_d z D)
    (sub : M.MemberSubset D C) : ∃ f, Shift Z z C D f V := by
  obtain ⟨_,_,_,_,fn,ran,m⟩ := h
  exact ⟨_,shift_of_move Z o cz club sub fn ran m⟩

theoremₛ trace (Z : M.Models ZF) (h : Moved_d (pairs Z) P z C D V)
    (g : Moved_d (pairs Z) P y B E W) (o : M.IsOrdinal z)
    (cz : M.MemberSubset C z) (club : Oc_club_d z D) (sub : M.MemberSubset D C)
    (yz : M.mem y z) (a : Oc_acc_d C y) (by' : M.MemberSubset B y) (cl : Oc_club_d y E)
    (eb : M.MemberSubset E B) (t : Trace C y B) (k : Trace D y E) : Trace V y W := by
  obtain ⟨_,_,_,p,fn,ran,m⟩ := h
  obtain ⟨_,_,_,q,gn,range,n⟩ := g
  have top := shift_of_move Z o cz club sub fn ran m
  have low := shift_of_move Z (o.mem yz) by' cl eb gn range n
  apply top.trace low k
  intro x u v e d
  have xy := cl.1.1 _ (low.arg d)
  exact (move_trace Z o cz yz a t k p q xy (m _ _ e)).unique Z (n _ _ d) (o.mem yz) by'

end Moved_d

end InfinitaryCombinatorics.Jensen.StrongGuessing

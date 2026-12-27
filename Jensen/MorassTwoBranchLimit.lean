import MorassTwoBranchComposition

/-! # Catching one input at an upper limit

At a limit only the input of the first difference must be caught.
Both horizontal images are then read through the same final factor.
This also works when the upper limit has countable cofinality.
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

set_predicate TracksAt_d / morassTwoTracksAt_m (D U k) in M :=
  ⟪∀ i ∈ k, ∀ a A m, Cell_d(U,i,a,A) → Leg_d(U,i,k,m) → TracksDifference_d(D,a,m)⟫

namespace UpperDiagram
variable (ctx : UpperDiagram Z D N U H)
include ctx

theoremₛ branch_limit (ln : M.IsLimitOrdinal N) (kh : M.mem k H)
    (lim : M.IsLimitOrdinal k) (prev : ∀ j, M.mem j k → TracksAt_d D U j) :
    TracksAt_d D U k := by
  intro i ik a A m ci l j ja x u v f g e r t p q first
  obtain ⟨c,C,ck⟩ := ctx.stages.1.cell kh
  have top : LimitRow Z D U H k c C := ⟨ctx.stages,ctx.ord,kh,lim,ck⟩
  have cn := ctx.bound _ kh _ _ ck
  have frame : GapFrame Z D N a c m :=
    ⟨ctx.low,ln,ctx.bound _ (ctx.ord.transitive _ kh _ ik) _ _ ci,cn,
      (ctx.stages.row kh ck).map ci l⟩
  obtain ⟨_,_,ty,_⟩ := first.1
  have tl := (ctx.low.bounds (frame.target p.1 p.2.2.2.1) (frame.image p) ty).1
  have uc := frame.em.le (.inr (frame.old p)) p.2.2.1
  obtain ⟨_,_,_,_,_,cw,pi,rk,tr,ht,_⟩ := top.catch_two ci l uc uc tl tl
  have bn := ctx.bound _ (ctx.ord.transitive _ kh _ rk.1) _ _ cw
  have last : GapFrame Z D N _ c _ := ⟨ctx.low,ln,bn,cn,tr.last⟩
  apply tr.difference_hit last (prev _ rk.1 _ pi.1 _ _ _ ci pi) ja p q first
  intro _ _ _ _ _ sq _
  exact last.read_point (.inr (last.old sq)) sq.2.2.1 ht

theoremₛ branch_step (ln : M.IsLimitOrdinal N) (kh : M.mem k H)
    (prev : ∀ j, M.mem j k → TracksAt_d D U j) : TracksAt_d D U k := by
  intro i ik a A m ci l
  rcases limit_or_next Z (ctx.ord.mem kh) ik with lim|⟨j,s⟩
  · exact ctx.branch_limit ln kh lim prev _ ik _ _ _ ci l
  rcases pred_cases Z s ik with rfl|ij
  · exact ctx.branch_successor ln kh s ci l
  have jk := s.predecessor_mem
  have jh := ctx.ord.transitive _ kh _ jk
  obtain ⟨b,B,cj⟩ := ctx.stages.1.cell jh
  obtain ⟨c,C,ck⟩ := ctx.stages.1.cell kh
  have row := ctx.stages.row kh ck
  obtain ⟨g,h,u,v,p⟩ := (row.triple ij jk ci).2 _ l
  have tr : Through D a b c m g h := ⟨ctx.stages.ord (ctx.ord.transitive _ kh _ ik) ci,
    (ctx.stages.row jh cj).map ci u,row.map cj v,row.map ci l,p⟩
  exact tr.tracks_difference ⟨ctx.low,ln,ctx.bound _ jh _ _ cj,ctx.bound _ kh _ _ ck,tr.last⟩
    (prev _ jk _ ij _ _ _ ci u) (ctx.branch_successor ln kh s cj v)

theoremₛ tracks (ln : M.IsLimitOrdinal N) (kh : M.mem k H) : TracksAt_d D U k := by
  obtainₛ X, read := ⟪j ∈ H | ¬ TracksAt_d(D,U,j)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨j,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨k,(read _).mpr ⟨kh,no⟩⟩
  obtain ⟨jh,bad⟩ := (read _).mp m
  exact bad (ctx.branch_step ln jh fun _ lj => Classical.byContradiction fun n =>
    min _ ((read _).mpr ⟨ctx.ord.transitive _ jh _ lj,n⟩) lj)

end UpperDiagram

end InfinitaryCombinatorics.Jensen.MorassTwo

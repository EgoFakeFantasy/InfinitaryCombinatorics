import MorassTwoShiftTrace

/-! # The full lower chain follows from the upper shifts

The domain is exactly the range of the partial graph P. The table
records every pivot arrow. It is already a transport and agrees on
the nose with the action along the terminal ancestor path.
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

/-- Only the first moving coordinate is needed for the horizontal chain. -/
set_predicate PivotRun_d / morassTwoPivotRun_m (D U H N J P) in M :=
  ⟪Climb_d(H,N,J,P) ∧ ∀ i j x y, rd_entry0_sat_l(i,x,P) →
    rd_entry0_sat_l(j,y,P) → i ∈ j → ∃ a A m d,
      Cell_d(U,i,a,A) ∧ Leg_d(U,i,j,m) ∧ Pivot_d(D,a,m,x,y,d)⟫

theoremₛ Shift_d.pivots (h : Shift_d U H N J P) (ctx : UpperDiagram Z D N U H) :
    PivotRun_d D U H N J P := by
  refine ⟨h.1,?_⟩
  intro i j x y ix jy ij
  exact (h.2 _ _ _ _ ix jy ij).pivot ctx (h.1.2.1 _ (h.1.1.fn.bound_l jy).1)
    ((h.1.1.strict ix jy).mp ij)

theoremₛ PivotRun_d.row_transport (h : PivotRun_d D U H N J P) (ctx : Along Z D N U V H p)
    (n : M.IsLimitOrdinal N) (tr : Traces_d P p) (tab : ShiftTable_d D N U P S R) :
    Transport Z D N S R := by
  have read {x : M.Domain} (m : M.mem x S) : M.mem x N := by
    obtain ⟨_,ix⟩ := (tab.1 _).mp m
    exact (h.1.1.fn.bound_l ix).2
  refine ⟨⟨ctx.low,n⟩,fun _ => read,?_,?_,?_,?_⟩
  · intro t tn
    obtain ⟨i,x,ix,tx⟩ := h.1.2.2.2 _ tn
    exact ⟨x,(tab.1 _).mpr ⟨i,ix⟩,tx⟩
  · intro x y a b xy
    obtain ⟨i,ix⟩ := (tab.1 _).mp a
    obtain ⟨j,jy⟩ := (tab.1 _).mp b
    obtain ⟨_,_,_,d,c,m,t⟩ := h.2 _ _ _ _ ix jy ((h.1.1.strict ix jy).mpr xy)
    exact ⟨d,(tab.2 _ (read b) _ _).mpr ⟨i,j,_,_,_,ix,jy,c,m,t⟩⟩
  · exact fun {_ _ _} _ b m => ((tab.2 _ (read b) _ _).mp m).leg
  intro x y z f g l a b c r s t
  obtain ⟨_,ix⟩ := (tab.1 _).mp a
  obtain ⟨_,jy⟩ := (tab.1 _).mp b
  obtain ⟨_,kz⟩ := (tab.1 _).mp c
  exact ((tab.2 _ (read b) _ _).mp r).product ((tab.2 _ (read c) _ _).mp s)
    ((tab.2 _ (read c) _ _).mp t) ctx h.1 tr ix jy kz

theoremₛ PivotRun_d.fold (h : PivotRun_d D U H N J P) (ctx : Along Z D N U V H p)
    (n : M.IsLimitOrdinal N) (tr : Traces_d P p) (tab : ShiftTable_d D N U P S R) :
    FoldRows_d D U H p N J S R := by
  have back {i x} (a : M.mem i J) (ix : Rd_entry_d i x p) : Rd_entry_d i x P := by
    obtain ⟨_,d⟩ := h.1.1.get a
    exact ctx.path.eq (tr _ _ d) ix ▸ d
  refine ⟨(transport_iff Z).mpr (h.row_transport ctx n tr tab),h.1.2.1,h.1.2.2.1,
    fun i a _ ix => (tab.1 _).mpr ⟨i,back a ix⟩,?_,?_⟩
  · intro t tn
    obtain ⟨i,x,ix,tx⟩ := h.1.2.2.2 _ tn
    exact ⟨i,(h.1.1.fn.bound_l ix).1,x,tr _ _ ix,tx⟩
  intro i a j b ij x y ix jy
  refine ⟨(h.1.1.strict (back a ix) (back b jy)).mp ij,?_⟩
  intro f m u v uv
  exact ((tab.2 _ (ctx.inside jy) _ _).mp m).rise ctx h.1 tr (back a ix) (back b jy) uv

theoremₛ Shift_d.row_transport (h : Shift_d U H N J P) (ctx : Along Z D N U V H p)
    (n : M.IsLimitOrdinal N) (tr : Traces_d P p) (tab : ShiftTable_d D N U P S R) :
    Transport Z D N S R :=
  (h.pivots ⟨ctx.low,ctx.ord,ctx.up,ctx.bound⟩).row_transport ctx n tr tab

theoremₛ Shift_d.fold (h : Shift_d U H N J P) (ctx : Along Z D N U V H p)
    (n : M.IsLimitOrdinal N) (tr : Traces_d P p) (tab : ShiftTable_d D N U P S R) :
    FoldRows_d D U H p N J S R :=
  (h.pivots ⟨ctx.low,ctx.ord,ctx.up,ctx.bound⟩).fold ctx n tr tab

end InfinitaryCombinatorics.Jensen.MorassTwo

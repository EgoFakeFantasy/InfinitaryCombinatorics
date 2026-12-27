import MorassTwoChangeStep

/-! # Realizing a marked comparison across a reset

The reset is inserted immediately after the selected source.
The final entrance starts at that same source coordinate and
lands strictly above the previous endpoint.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ChangeBridge_d / morassTwoChangeBridge_m
    (κ D U i a x f β t F W l y g) in M using I :=
  ⟪i ∈ l ∧ a ∈ y ∧ TowerAt_d(κ,F,W,l) ∧ Keeps_d(D,U,i,F,W) ∧
    Pt_d(W,l,y) ∧ (∃ r ∈ l, BottomMove_d(W,i,r)) ∧
    RowMark_d(F,y,β,g) ∧ Change_d(F,W,i,x,f,l,y,g,t)⟫

set_predicate ActiveSplit_d / morassTwoActiveSplit_m (D U i j x y m d) in M :=
  ⟪Formula.satisfies_isSuccessor_iff(j,i) ∧ Leg_d(U,i,j,m) ∧ Map_d(D,x,y,d) ∧
    First_d(D,x,d,m) ∧ ∃ A b B, Cell_d(U,i,y,A) ∧ Cell_d(U,j,b,B) ∧ Right_d(D,y,b,x,m)⟫

set_predicate LastPivot_d / morassTwoLastPivot_m (D U i j x y d) in M :=
  ⟪∃ k m, i ∈ k ∧ ActiveSplit_d(D,U,k,j,x,y,m,d)⟫

theoremₛ CommonBranch_d.change_last (branch : CommonBranch_d (pairs Z)
      κ E V H b x u α X F K W R k l y c w m n)
    (base : Base Z ω κ) (src : Tower_d (pairs Z) κ D N U H i a)
    (mid : Tower_d (pairs Z) κ E B V L H b) (keep : Keeps_d D U i E V)
    (reset : BottomMove_d V i H) (xa : M.mem x a)
    (os : M.IsOrdinal σ) (ob : M.IsOrdinal β) (ba : M.mem β α)
    (oa : M.IsOrdinal α) (af : Arrow_d σ u f) (at' : Arrow_d σ β t)
    (cuts : CutImage_d t f X) :
    ∃ g, ChangeBridge_d (pairs Z) κ D U i a x f β t F W l y g ∧ LastPivot_d F W i l x y m := by
  obtain ⟨hk,lk,top,later,⟨_,ck⟩,⟨leg,⟨_,cy⟩,exact',room⟩,n₀,rt,first,_,all⟩ := branch
  have ctx := top.upper base.ord
  have lh := top.2.2.2.2.2.1.predecessor_mem
  have ih := src.2.2.2.2.2.1.predecessor_mem
  have jh := mid.2.2.2.2.2.1.predecessor_mem
  have p := keep.compose later (mid.at_index base.ord) (.inr ih)
  have oh := ctx.ord.mem lh
  have hl := oh.transitive _ lk.predecessor_mem _ hk
  have il := oh.transitive _ hl _ ih
  have ik := (oh.mem lk.predecessor_mem).transitive _ hk _ ih
  obtain ⟨_,ci⟩ := src.2.2.2.2.2.2.2.1
  have ci' := (p.1 _ (.inl rfl) _ _).mpr ci
  obtain ⟨_,cl⟩ := top.2.2.2.2.2.2.2.1
  have act := ctx.right_action lh ik ci' ck cl n₀ rt xa leg first
  obtain ⟨g,a₀,e⟩ := all.change os ob (fun _ l => oa.transitive _ ba _ l) af at' cuts exact'
  have ay := ctx.grow (ctx.ord.transitive _ lh _ lk.predecessor_mem) ik ci' ck
  have old := reset.copy (later.copies mid).2 (mid.2.2.2.2.1.transitive _ jh _ ih) jh
  exact ⟨g,⟨il,ay,top.at_index base.ord,p,act.1.at_rows.2.2,⟨H,hl,old⟩,
    ⟨w,_,cy,a₀⟩,m,act,room.bounded ⟨β,ba⟩ cy,e⟩,
    k,n,ik,lk,n₀,leg,first,_,_,_,ck,cl,rt⟩

theoremₛ CommonBranch_d.change (branch : CommonBranch_d (pairs Z)
      κ E V H b x u α X F K W R k l y c w m n)
    (base : Base Z ω κ) (src : Tower_d (pairs Z) κ D N U H i a)
    (mid : Tower_d (pairs Z) κ E B V L H b) (keep : Keeps_d D U i E V)
    (reset : BottomMove_d V i H) (xa : M.mem x a)
    (os : M.IsOrdinal σ) (ob : M.IsOrdinal β) (ba : M.mem β α)
    (oa : M.IsOrdinal α) (af : Arrow_d σ u f) (at' : Arrow_d σ β t)
    (cuts : CutImage_d t f X) : ∃ g, ChangeBridge_d (pairs Z) κ D U i a x f β t F W l y g := by
  obtain ⟨g,h,_⟩ := branch.change_last base src mid keep reset xa os ob ba oa af at' cuts
  exact ⟨g,h⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

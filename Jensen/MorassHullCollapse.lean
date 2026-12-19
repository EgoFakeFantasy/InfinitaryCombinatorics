import MorassHullClub
import SquareConstructible

/-! # Collapse at the club of exact hull intersections

Apply the same archived hierarchy as in the square proof. The
image of κ is exactly the row index. The target level is generated
by that ordinal and the transported finite parameter.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate HullChart_d / hullChart_m (ω κ A U L B E p i) in M using I :=
  ⟪∃ X, Hull_d(U,B,E,i,p,p,X) ∧ Few_d(κ,X) ∧ (∀ x ∈ κ, x ∈ X ↔ x ∈ i) ∧
    ∃ V ∈ U, ∃ N D R F t m j,
      Level_d(A,V,N,D,R,F) ∧ Few_d(κ,V) ∧ Seg_d(R,F,t) ∧
      Transitions.iso_sat(X,V,j) ∧ Respects_d(j,L,N) ∧
      FixedBy_d(j,i) ∧ rd_entry0_sat_l(κ,i,j) ∧
      Copies_d(j,p,m) ∧ Finite_d(ω,m) ∧ Hull_d(V,D,t,i,m,m,V)⟫

theoremₛ archived_chart (base : Base Z ω κ) (arc : Hierarchy Z ω A)
    (src : Level_d A U L B W E) (ku : M.mem κ U)
    (pu : M.MemberSubset p U) (kp : M.mem κ p) (fp : Finite_d (pairs Z) ω p)
    (ik : M.mem i κ) (lim : M.IsLimitOrdinal i) (fix : Fix_d B E κ p i) :
    HullChart_d (pairs Z) ω κ A U L B E p i := by
  have good := arc.good src
  have spec : SparseBasis Z ω U B W E := ⟨good.toBasis,good.sparseBase,good.sparseTop⟩
  obtain ⟨X,h⟩ := good.hull (sub_comp (base.ord.transitive _ ik) (good.tr _ ku)) pu pu
  have cut := h.fix_iff.mp fix
  have small := spec.small_hull base (few_mem Z ik) fp fp h
  obtain ⟨V,N,D,R,F,t,j,v,vu,seg,g⟩ :=
    arc.collapse src (Seg_d.refl _ _) h.1 h.2.1.2.2.2.1 h.2.1.2.2.2.2
  obtain ⟨m,cp⟩ := copy_ex Z g.sy.iso h.2.1.2.1
  have dst := arc.good v
  have cc : Condensed Z ω U B W E κ p X i V D R t m j :=
    ⟨good.toBasis,dst.toBasis.cut seg.1,lim,base.ord.transitive _ ik,h,cut,
      g.sy,g.base,dst.tr,cp⟩
  have fm := cp.finite Z base.hw g.sy.iso fp
  have tail : SparseBasis Z ω V D R t :=
    ⟨cc.dst,dst.sparseBase,dst.sparseTop.sub Z seg.1⟩
  have sv := tail.small_hull base (few_mem Z ik) fm fm cc.gen
  have lt := vu.resolve_left fun eq =>
    (sv.sub (show M.MemberSubset κ V from eq.symm ▸ good.tr _ ku)).strict base.reg.isCardinal
      (ZF.exists_inclusionInjection Z (pairs Z) (sub_id _))
  exact ⟨X,h,small,fun x xk => ⟨cut x xk,h.2.1.1 x⟩,V,lt,N,D,R,F,t,m,j,v,sv,seg,
    g.sy.iso,g.order,cc.id,cc.mark (h.2.1.2.1 _ kp),cp,fm,cc.gen⟩

end InfinitaryCombinatorics.Jensen.Morass

import MorassSmall
import FinePeak
import FineSmallHull

/-! # Small hulls at uncountable regular cardinals

Index the hulls of finite seeds by the internal finite subsets of
the original seed. The square construction already supplies finite
support compactness and a countable bound for each such hull.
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

theoremₛ Base.finite_seeds (base : Base Z ω κ) (m : Few_d (pairs Z) κ i) :
    ∃ J, (∀ a, M.mem a J ↔ M.MemberSubset a i ∧ Finite_d (pairs Z) ω a) ∧
      Few_d (pairs Z) κ J := by
  obtain ⟨_,ak,f⟩ := m
  obtain ⟨_,nk,n,an,_⟩ := ZF.common_cardinal_l (pairs Z) Z base.ord base.wk ak base.wk
  obtain ⟨J,c,b⟩ := ZF.finite_family_space_l (pairs Z) Z base.hw n (smaller Z f an)
  exact ⟨J,c,_,nk,b⟩

structure SparseBasis (Z : M.Models ZF) (ω U B W s : M.Domain) : Prop
    extends Basis Z ω U B W s where
  sparseBase : Sparse_d (pairs Z) ω B
  sparseTop : Sparse_d (pairs Z) ω s

namespace SparseBasis
variable (data : SparseBasis Z ω U B W s) (base : Base Z ω κ)
include data base

theoremₛ small_hull (m : Few_d (pairs Z) κ i) (fp : Finite_d (pairs Z) ω p)
    (fq : Finite_d (pairs Z) ω q) (h : Hull_d U B s i p q X) :
    Few_d (pairs Z) κ X := by
  let I := pairs Z
  obtain ⟨J,read,size⟩ := base.finite_seeds m
  obtainₛ V, pow := ⟪𝒫(U)⟫
  obtainₛ F, fn, val := ⟪a ∈ J ↦ Y ∈ V | Hull_d(U,B,s,a,p,q,Y)⟫ using I
  case total =>
    intro a aj
    exact data.hull (sub_comp ((read _).mp aj).1 (sub_comp h.2.1.1 h.1))
      (sub_comp h.2.1.2.1 h.1) (sub_comp h.2.1.2.2.1 h.1)
  case unique => exact fun _ _ _ _ a b => a.unique Z b
  case bound => exact fun _ _ _ a => (pow _).mpr a.1
  obtainₛ D, ran := ⟪ranₛ(F)⟫ using I
  have get a (ai : M.MemberSubset a i) (fa : Finite_d I ω a) :
      ∃ Y, M.mem Y D ∧ Hull_d U B s a p q Y := by
    obtain ⟨Y,_,e⟩ := fn.2.2 _ ((read _).mpr ⟨ai,fa⟩)
    exact ⟨Y,(ran _).mpr ⟨_,e⟩,((val _ _).mp e).2⟩
  have lift Y (yd : M.mem Y D) :
      ∃ a, M.MemberSubset a i ∧ Finite_d I ω a ∧ Hull_d U B s a p q Y := by
    obtain ⟨a,e⟩ := (ran _).mp yd
    obtain ⟨aj,g⟩ := (val _ _).mp e
    exact ⟨a,((read _).mp aj).1,((read _).mp aj).2,g⟩
  obtainₛ E, empty := ⟪∅[M]⟫
  obtain ⟨Y,yd,g⟩ := get E (fun x m => (empty x m).elim) (ZF.finite_empty_l I Z base.hw empty)
  have dir : Directed_d D := by
    refine ⟨⟨Y,yd⟩,?_⟩
    intro A ma T mt
    obtain ⟨a,ai,fa,ha⟩ := lift A ma
    obtain ⟨b,bi,fb,hb⟩ := lift T mt
    obtainₛ c, add := ⟪a ∪ b⟫
    obtain ⟨L,ld,j⟩ := get c (fun x m => ((add x).mp m).elim (ai x) (bi x))
      (ZF.finite_union_l I Z base.hw fa fb add)
    exact ⟨L,ld,ha.seed_mono j (fun x m => (add x).mpr (.inl m)),
      hb.seed_mono j (fun x m => (add x).mpr (.inr m))⟩
  have cov : Fine.Covered_d D i := by
    intro x xi
    obtain ⟨T,f,c⟩ := singleton_ex Z base.hw x
    obtain ⟨L,ld,j⟩ := get T (fun y m => ((c y).mp m).symm ▸ xi) f
    exact ⟨L,ld,j.2.1.1 x ((c x).mpr rfl)⟩
  have closed A (ma : M.mem A D) : Shut_d B A ∧ Shut_d s A := by
    obtain ⟨_,_,_,k⟩ := lift A ma
    exact k.2.1.2.2.2
  have all := h.covered Z base.hw data.base data.top dir cov
    (fun x m => ⟨Y,yd,g.2.1.2.1 _ m⟩) (fun x m => ⟨Y,yd,g.2.1.2.2.1 _ m⟩)
    (fun A ma => (closed A ma).1) (enforced_of_all fun A ma => (closed A ma).2)
  obtainₛ L, un := ⟪⋃D⟫
  obtain ⟨_,nk,b⟩ := size.subsize (range_small base.choice fn ran)
  have small : Few_d I κ L := by
    apply ZFC.small_union_l I base.choice base.hw base.reg base.wk nk b un
    intro A ma
    obtain ⟨a,_,f,k⟩ := lift A ma
    obtainₛ t, add := ⟪a ∪ p⟫
    have tU : M.MemberSubset t U := fun x m => k.1 _ (((add x).mp m).elim
      (k.2.1.1 x) (k.2.1.2.1 x))
    obtain ⟨T,v⟩ := data.hull (i := E) (fun x m => (empty x m).elim) tU
      (sub_comp k.2.1.2.2.1 k.1)
    have cnt := data.countable_hull base.choice data.sparseBase data.sparseTop v empty
      (ZF.finite_union_l I Z base.hw f fp add) fq
    exact ⟨ω,base.wk,count_sub Z cnt (k.below v (sub_id _)
      (fun x m => v.2.1.2.1 x ((add x).mpr (.inl m)))
      (fun x m => v.2.1.2.1 x ((add x).mpr (.inr m))) v.2.1.2.2.1)⟩
  exact small.sub fun x m => (un x).mpr (all _ m)

end SparseBasis

end InfinitaryCombinatorics.Jensen.Morass

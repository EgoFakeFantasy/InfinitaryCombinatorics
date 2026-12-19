import MorassHullBound

/-! # Club many exact initial intersections

Iterate the hull bound internally along ω. The supremum stays
below κ. Every element of its hull is already present at an
earlier stage, by the initial capture lemma used for square.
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

namespace SparseBasis
variable (data : SparseBasis Z ω U B W s) (base : Base Z ω κ)
include data base

theoremₛ unbounded (ku : M.MemberSubset κ U)
    (pu : M.MemberSubset p U) (fin : Finite_d (pairs Z) ω p) (bk : M.mem b κ) :
    ∃ l, M.mem l κ ∧ M.mem b l ∧ M.IsLimitOrdinal l ∧ Fix_d B s κ p l := by
  let I := pairs Z
  obtainₛ R, _rel, edge := ⟪i, j ∈ κ | HullStep_d(U,B,s,κ,p,i,j)⟫ using I
  have next i (ik : M.mem i κ) : ∃ j, M.mem j κ ∧ Rd_entry_d i j R := by
    obtain ⟨j,jk,t⟩ := data.step base ku pu fin ik
    exact ⟨j,jk,(edge _ _).mpr ⟨ik,jk,t⟩⟩
  obtain ⟨D,bd,dk,_,cnt,step⟩ := countable_chain base.choice base.hw bk next
    (fun i j r => (base.ord.mem ((edge _ _).mp r).2.1).transitive _ ((edge _ _).mp r).2.2.1)
  obtainₛ l, un := ⟪⋃D⟫
  have dl : M.MemberSubset D l := by
    intro i m
    obtain ⟨j,n,e⟩ := step i m
    exact (un i).mpr ⟨j,n,((edge _ _).mp e).2.2.1⟩
  have sub : M.MemberSubset l κ := by
    intro x m
    obtain ⟨j,n,xj⟩ := (un x).mp m
    exact base.ord.transitive _ (dk j n) _ xj
  have tr : M.TransitiveSet l := by
    intro x m y yx
    obtain ⟨j,n,xj⟩ := (un x).mp m
    exact (un y).mpr ⟨j,n,(base.ord.mem (dk j n)).transitive _ xj _ yx⟩
  have o := KP.ordinal_of_transitive_l (ZF.modelsKP Z) tr (fun x m => base.ord.mem (sub x m))
  have lim : M.IsLimitOrdinal l := ⟨o,⟨b,dl b bd⟩,fun x m =>
    ((un x).mp m).imp fun j v => ⟨dl j v.1,v.2⟩⟩
  have small : Few_d I κ l := ZFC.small_union_l I base.choice base.hw base.reg base.wk
    base.wk cnt un (fun i m => few_mem Z (dk _ m))
  obtain ⟨X,h⟩ := data.hull (sub_comp sub ku) pu pu
  refine ⟨l,small.below base.reg.isCardinal o,dl _ bd,lim,h.fix_iff.mpr ?_⟩
  intro x xk m
  obtain ⟨i,il,Y,g,y⟩ := data.initial_point lim h m
  obtain ⟨j,jd,ij⟩ := (un i).mp il
  obtain ⟨k,kd,e⟩ := step j jd
  obtain ⟨_,_,_,_,u,v⟩ := (edge j k).mp e
  exact tr _ (dl _ kd) _ (v _ xk (g.seed_mono u ((base.ord.mem (dk j jd)).transitive _ ij) _ y))

theoremₛ club (ku : M.MemberSubset κ U) (pu : M.MemberSubset p U)
    (fin : Finite_d (pairs Z) ω p) :
    ∃ C, ClubIn C κ ∧ ∀ i, M.mem i C ↔ M.mem i κ ∧ M.IsLimitOrdinal i ∧ Fix_d B s κ p i := by
  obtainₛ C, read := ⟪i ∈ κ | Formula.satisfies_isLimitOrdinal_iff(i) ∧ Fix_d(B,s,κ,p,i)⟫
  refine ⟨C,⟨fun _ m => ((read _).mp m).1,?_,?_⟩,read⟩
  · intro b bk
    obtain ⟨i,ik,bi,a⟩ := data.unbounded base ku pu fin bk
    exact ⟨i,ik,(read i).mpr ⟨ik,a⟩,bi⟩
  intro l lk ne cof
  have o := base.ord.mem lk
  have lim : M.IsLimitOrdinal l := ⟨o,ne,fun x m =>
    (cof x m).imp fun _ v => ⟨v.1,v.2.2⟩⟩
  obtain ⟨X,h⟩ := data.hull (sub_comp (base.ord.transitive _ lk) ku) pu pu
  refine (read _).mpr ⟨lk,lim,h.fix_iff.mpr ?_⟩
  intro x xk m
  obtain ⟨i,il,Y,g,y⟩ := data.initial_point lim h m
  obtain ⟨j,jl,jc,ij⟩ := cof _ il
  obtain ⟨T,t,b⟩ := ((read j).mp jc).2.2
  have yt := g.2.2 T ⟨sub_comp ((o.mem jl).transitive _ ij) t.1,t.2⟩
  exact o.transitive _ jl _ (b x xk (yt _ y))

end SparseBasis

end InfinitaryCombinatorics.Jensen.Morass

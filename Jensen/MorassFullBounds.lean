import MorassTableGeneration

/-! # Simultaneous fixed points below a closure point

At stage i, for each finite parameter in the i-hull, select one
fixed point above i. A single common bound then serves all smaller
ordinals for all of these parameters.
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

set_predicate FullStep_d / fullStepMorass_m (ω U B s θ κ p i j) in M using I :=
  ⟪κ ∈ j ∧ ∃ X, Hull_d(U,B,s,i,p,p,X) ∧ (∀ x ∈ θ, x ∈ X → x ∈ j) ∧
    ∀ q, Finite_d(ω,q) → Incl_d(q,X) → ∃ b ∈ j, i ∈ b ∧ Fix_d(B,s,θ,q,b)⟫

variable (I : kpair_convention_l.Interpretation M) in

set_predicate FullHull_d / fullHullMorass_m (ω U B s θ p β X) in M using I :=
  ⟪Hull_d(U,B,s,β,p,p,X) ∧ (∀ x ∈ θ, x ∈ X → x ∈ β) ∧
    ∀ q, Finite_d(ω,q) → Incl_d(q,X) →
      ∀ z ∈ β, ∃ b ∈ β, z ∈ b ∧ Fix_d(B,s,θ,q,b)⟫

structure FullStages (Z : M.Models ZF) (ω U B W s θ κ p : M.Domain) : Prop where
  base : Base Z ω θ
  src : SparseBasis Z ω U B W s
  tu : M.MemberSubset θ U
  kt : M.mem κ θ
  pu : M.MemberSubset p U
  fin : Finite_d (pairs Z) ω p

namespace FullStages
variable (ctx : FullStages Z ω U B W s θ κ p)
include ctx

theoremₛ step (it : M.mem i θ) :
    ∃ j, M.mem j θ ∧ FullStep_d (pairs Z) ω U B s θ κ p i j := by
  let I := pairs Z
  obtain ⟨a,at',_,X,h,bnd⟩ := ctx.src.step ctx.base ctx.tu ctx.pu ctx.fin it
  have small := ctx.src.small_hull ctx.base (few_mem Z it) ctx.fin ctx.fin h
  obtain ⟨J,seed,sz⟩ := ctx.base.finite_seeds small
  obtainₛ T, un := ⟪J ∪ θ⟫
  obtainₛ R, _rel, read := ⟪q, j ∈ T | ∃ b ∈ j, i ∈ b ∧ Fix_d(B,s,θ,q,b)⟫ using I
  obtain ⟨l,lt,all⟩ := ctx.base.stage_of_table un read sz (by
    intro q m
    obtain ⟨qx,fq⟩ := (seed _).mp m
    obtain ⟨b,bt,ib,_,g⟩ := ctx.src.unbounded ctx.base ctx.tu (sub_comp qx h.1) fq it
    obtain ⟨j,jt,bj⟩ := ctx.base.lim.2.2 b bt
    exact ⟨j,jt,b,bj,ib,g⟩) (by
    rintro q _ d _ j jt dj ⟨b,bd,ib,g⟩
    exact ⟨b,(ctx.base.ord.mem jt).transitive _ dj _ bd,ib,g⟩)
  obtain ⟨k,kt,ak,lk⟩ := higher Z ctx.base.lim at' lt
  obtain ⟨j,jt,kj,above⟩ := higher Z ctx.base.lim kt ctx.kt
  have tr := (ctx.base.ord.mem jt).transitive
  refine ⟨j,jt,above,X,h,fun x xt m => tr _ (tr _ kj _ ak) _ (bnd x xt m),?_⟩
  intro q fq qx
  obtain ⟨b,bl,ib,g⟩ := all q ((seed _).mpr ⟨qx,fq⟩)
  exact ⟨b,tr _ (tr _ kj _ lk) _ bl,ib,g⟩

theoremₛ closed (lim : M.IsLimitOrdinal β) (bt : M.mem β θ)
    (close : ∀ i, M.mem i β → ∃ j, M.mem j β ∧ FullStep_d (pairs Z) ω U B s θ κ p i j) :
    M.mem κ β ∧ ∃ X, FullHull_d (pairs Z) ω U B s θ p β X := by
  obtain ⟨a,ab⟩ := lim.2.1
  obtain ⟨_,jb,kj,_⟩ := close _ ab
  obtain ⟨X,h⟩ := ctx.src.hull (sub_comp (ctx.base.ord.transitive _ bt) ctx.tu) ctx.pu ctx.pu
  refine ⟨lim.1.transitive _ jb _ kj,X,h,?_,?_⟩
  · intro x xt m
    obtain ⟨i,ib,Y,g,y⟩ := ctx.src.initial_point lim h m
    obtain ⟨_,jb,_,_,k,b,_⟩ := close _ ib
    exact lim.1.transitive _ jb _ (b x xt (g.seed_mono k (sub_id _) _ y))
  intro q fq qx z zb
  obtain ⟨a,ab,Y,g,sub⟩ := ctx.src.initial_capture lim h fq qx
  obtain ⟨i,ib,ai,zi⟩ := higher Z lim ab zb
  obtain ⟨j,jb,_,_,k,_,all⟩ := close _ ib
  obtain ⟨b,bj,ib',fix⟩ := all _ fq
    (sub_comp sub (g.seed_mono k ((lim.1.mem ib).transitive _ ai)))
  have bb := lim.1.transitive _ jb _ bj
  exact ⟨b,bb,(lim.1.mem bb).transitive _ ib' _ zi,fix⟩

theoremₛ club : ∃ C, Oc_club_d θ C ∧ ∀ β, M.mem β C → M.mem β θ ∧
    M.IsLimitOrdinal β ∧ M.mem κ β ∧ ∃ X, FullHull_d (pairs Z) ω U B s θ p β X := by
  let I := pairs Z
  obtainₛ R, _rel, read := ⟪i, j ∈ θ | FullStep_d(ω,U,B,s,θ,κ,p,i,j)⟫ using I
  let ρ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  let φ : BinarySchema 1 := {code :=
    closedₛ (rd_entry0_m (.bound 1) .newest (.bound 2))}
  have val i j : φ.denote ρ i j ↔ Rd_entry_d i j R := readₛ rd_entry0_sat_l Z.1 ..
  obtain ⟨F,f,spec⟩ := ZFC.uniformize_formula_l I ctx.base.choice φ ρ (X := θ) (Y := θ)
    (fun i ik => (ctx.step ik).imp fun j v =>
      ⟨v.1,(val _ _).mpr ((read _ _).mpr ⟨ik,v⟩)⟩)
  obtain ⟨C,c,pts⟩ := oc_fn_club_l I Z ctx.base.hw ctx.base.wk ctx.base.reg
    (fn0_of_function_l (ZF.modelsKP Z) f)
  refine ⟨C,c,?_⟩
  intro i m
  obtain ⟨ik,lim,k⟩ := (pts i).mp m
  refine ⟨ik,lim,ctx.closed lim ik ?_⟩
  intro l li
  obtain ⟨j,_,e⟩ := f.2.2 _ (ctx.base.ord.transitive _ ik _ li)
  exact ⟨j,k _ _ li e,((read _ _).mp ((val _ _).mp (spec _ _ e))).2.2⟩
end FullStages

end InfinitaryCombinatorics.Jensen.Morass

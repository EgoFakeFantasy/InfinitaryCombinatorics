import MorassCombinedStage
import MorassSmallClub

/-! # A club of simultaneous witness choices

Take closure points of one function on the seed cardinal. Each
finite subset of the resulting hull appeared strictly earlier,
so one step handles all requests supported by that finite set.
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
set_predicate WitnessStep_d / witnessStepMorass_m (ω A κ β U B W s p i j) in M using I :=
  ⟪∃ X Y D, Hull_d(U,B,s,i,p,p,X) ∧ Hull_d(U,B,s,j,p,p,Y) ∧ κ ∈ Y ∧
    (∀ x ∈ κ, x ∈ X → x ∈ j) ∧ Incl_d(X,D) ∧ β ∈ D ∧
    CombinedStage_d(ω,A,κ,β,U,B,W,s,D,j,Y)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate WitnessHull_d / witnessHullMorass_m (ω A κ β U B W s p i X) in M using I :=
  ⟪Hull_d(U,B,s,i,p,p,X) ∧ κ ∈ X ∧ Fix_d(B,s,κ,p,i) ∧
    ∀ q, Finite_d(ω,q) → Incl_d(q,X) →
      ∃ D, Incl_d(q,D) ∧ β ∈ D ∧ CombinedStage_d(ω,A,κ,β,U,B,W,s,D,i,X)⟫

namespace TopSpan
variable (top : TopSpan Z ω T A κ β U L B W E s p)
include top

theoremₛ witness_step (ik : M.mem i κ) :
    ∃ j, M.mem j κ ∧ WitnessStep_d (pairs Z) ω A κ β U B W s p i j := by
  have lad := top.ladder
  have base := top.base
  have c := lad.gen.2.2.1
  obtain ⟨a,ak,_,X,h,bound⟩ := lad.src.step base c.1 c.2.1 lad.gen.1 ik
  have small := lad.src.small_hull base (few_mem Z ik) lad.gen.1 lad.gen.1 h
  obtainₛ F, one := ⟪{β}⟫
  obtainₛ D, un := ⟪X ∪ F⟫
  have sz := base.union small
    (base.one (fun _ _ a b => ((one _).mp a).trans ((one _).mp b).symm)) un
  obtain ⟨l,lk,next⟩ := top.combined sz
  obtain ⟨k,kk,_,d,m⟩ := lad.src.initial_point base.lim lad.gen.2 (top.loc.2.1 _ top.sm.1)
  obtain ⟨v,vk,av,lv⟩ := higher Z base.lim ak lk
  obtain ⟨j,jk,vj,kj⟩ := higher Z base.lim vk kk
  obtain ⟨Y,g⟩ := lad.at_seed jk
  obtain ⟨_,u⟩ := lad.at_seed lk
  have o := base.ord.mem jk
  have inc := o.transitive _ vj
  have sub := o.transitive _ (inc _ lv)
  exact ⟨j,jk,X,Y,D,h,g,d.seed_mono g (o.transitive _ kj) _ m,
    fun x xk r => o.transitive _ (inc _ av) _ (bound x xk r),
    fun x r => (un x).mpr (.inl r),(un _).mpr (.inr ((one _).mpr rfl)),
    top.later (next _ u) sub (u.seed_mono g sub)⟩

theoremₛ witness_club :
    ∃ C, Oc_club_d κ C ∧ ∀ i, M.mem i C → M.mem i κ ∧ M.IsLimitOrdinal i ∧
      ∃ X, WitnessHull_d (pairs Z) ω A κ β U B W s p i X := by
  let I := pairs Z
  obtainₛ R, _rel, read := ⟪l, j ∈ κ | WitnessStep_d(ω,A,κ,β,U,B,W,s,p,l,j)⟫ using I
  obtain ⟨C,club,ok⟩ := top.base.closure_points read (fun _ => top.witness_step)
  refine ⟨C,club,?_⟩
  intro i ic
  obtain ⟨ik,lim,close⟩ := ok i ic
  obtain ⟨X,h⟩ := top.ladder.at_seed ik
  refine ⟨ik,lim,X,h,?_,h.fix_iff.mpr ?_,?_⟩
  · obtain ⟨l,li⟩ := lim.2.1
    obtain ⟨_,ji,_,_,_,_,k,m,_⟩ := close l li
    exact k.seed_mono h (lim.1.transitive _ ji) _ m
  · intro x xk xx
    obtain ⟨l,li,_,g,m⟩ := top.ladder.src.initial_point lim h xx
    obtain ⟨_,ji,_,_,_,u,_,_,b,_⟩ := close l li
    exact lim.1.transitive _ ji _ (b x xk (g.seed_mono u (sub_id _) _ m))
  intro q fq qx
  obtain ⟨l,li,_,g,m⟩ := top.ladder.src.initial_capture lim h fq qx
  obtain ⟨_,ji,_,_,D,u,d,_,_,sub,bd,r⟩ := close l li
  have inc := lim.1.transitive _ ji
  exact ⟨D,sub_comp (sub_comp m (g.seed_mono u (sub_id _))) sub,bd,
    top.later r inc (d.seed_mono h inc)⟩

end TopSpan

end InfinitaryCombinatorics.Jensen.Morass

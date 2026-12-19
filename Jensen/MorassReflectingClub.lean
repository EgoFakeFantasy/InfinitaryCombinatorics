import MorassBoundStage
import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! # A club of heights reflecting the earlier cuts

Take closure points of one internally chosen step function.
It bounds the κ-part, answers all finite requests from the old
hull and brings the distinguished point κ into the new hull.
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
set_predicate ReflectionStep_d / reflectionStepMorass_m (ω U B W s κ β p i j) in M using I :=
  ⟪∃ X Y, Hull_d(U,B,s,i,p,p,X) ∧ Hull_d(U,B,s,j,p,p,Y) ∧ κ ∈ Y ∧
    (∀ x ∈ κ, x ∈ X → x ∈ j) ∧
    ∀ q, Finite_d(ω,q) → Incl_d(q,X) →
      ∀ z ∈ X, z ∈ β → BoundsFor_d(U,B,W,s,β,p,q,z,j)⟫

namespace BoundStages
variable (ctx : BoundStages Z ω κ U B W s β p)
include ctx

theoremₛ step (ku : M.mem κ U) (ik : M.mem i κ) :
    ∃ j, M.mem j κ ∧ ReflectionStep_d (pairs Z) ω U B W s κ β p i j := by
  have o := ctx.base.ord
  have c := ctx.gen.2.2.1
  obtain ⟨a,ak,_,X,h,b⟩ := ctx.src.step ctx.base c.1 c.2.1 ctx.gen.1 ik
  have small := ctx.src.small_hull ctx.base (few_mem Z ik) ctx.gen.1 ctx.gen.1 h
  obtain ⟨l,lk,next⟩ := ctx.parameters h.1 small
  obtain ⟨k,kk,D,d,md⟩ := ctx.src.initial_point ctx.base.lim ctx.gen.2 ku
  obtain ⟨v,vk,av,lv⟩ := higher Z ctx.base.lim ak lk
  obtain ⟨j,jk,vj,kj⟩ := higher Z ctx.base.lim vk kk
  obtain ⟨Y,g⟩ := ctx.src.hull (sub_comp (o.transitive _ jk) c.1) c.2.1 c.2.1
  have sub := (o.mem jk).transitive _ vj
  refine ⟨j,jk,X,Y,h,g,d.seed_mono g ((o.mem jk).transitive _ kj) _ md,
    fun x xk m => (o.mem jk).transitive _ (sub _ av) _ (b x xk m),?_⟩
  intro q fq qx z zx zb r a
  exact (next q fq qx z zx zb r a).mono ctx.src.toBasis ctx.gen o jk (sub _ lv)

theoremₛ closed (lim : M.IsLimitOrdinal i) (ik : M.mem i κ)
    (close : ∀ l, M.mem l i → ∃ j, M.mem j i ∧ ReflectionStep_d (pairs Z) ω U B W s κ β p l j) :
    ReflectingHeight_d (pairs Z) ω U B W s κ β p i := by
  have c := ctx.gen.2.2.1
  obtain ⟨X,h⟩ := ctx.src.hull (sub_comp (ctx.base.ord.transitive _ ik) c.1) c.2.1 c.2.1
  refine ⟨X,h,?_,?_,?_⟩
  · obtain ⟨l,li⟩ := lim.2.1
    obtain ⟨_,ji,_,_,_,f,m,_⟩ := close _ li
    exact f.seed_mono h (lim.1.transitive _ ji) _ m
  · intro x xk m
    obtain ⟨l,li,Y,g,y⟩ := ctx.src.initial_point lim h m
    obtain ⟨_,ji,_,_,f,_,_,b,_⟩ := close _ li
    exact lim.1.transitive _ ji _ (b x xk (g.seed_mono f (sub_id _) _ y))
  intro q fin qx z zb zx r req
  obtainₛ Q, add := ⟪q ∪ {z}⟫
  have sub : M.MemberSubset Q X := fun x m =>
    ((add x).mp m).elim (qx x) (fun e => e.symm ▸ zx)
  obtain ⟨l,li,Y,g,qy⟩ := ctx.src.initial_capture lim h
    (ZF.finite_insert_l (pairs Z) Z ctx.base.hw fin add) sub
  obtain ⟨_,ji,_,_,f,_,_,_,all⟩ := close _ li
  have lift := sub_comp qy (g.seed_mono f (sub_id _))
  obtain ⟨T,t,b,bb,l',bm,k⟩ := all q fin
    (fun x m => lift _ ((add x).mpr (.inl m))) z (lift _ ((add z).mpr (.inr rfl))) zb r req
  exact ⟨b,bb,l',t.seed_mono h (lim.1.transitive _ ji) _ bm,k⟩

theoremₛ club (ku : M.mem κ U) :
    ∃ C, Oc_club_d κ C ∧ ∀ i, M.mem i C → M.mem i κ ∧ M.IsLimitOrdinal i ∧
      ReflectingHeight_d (pairs Z) ω U B W s κ β p i := by
  let I := pairs Z
  obtainₛ R, _rel, read := ⟪i, j ∈ κ | ReflectionStep_d(ω,U,B,W,s,κ,β,p,i,j)⟫ using I
  let ρ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  let φ : BinarySchema 1 := {code :=
    closedₛ (rd_entry0_m (.bound 1) .newest (.bound 2))}
  have val i j : φ.denote ρ i j ↔ Rd_entry_d i j R := readₛ rd_entry0_sat_l Z.1 ..
  obtain ⟨F,f,spec⟩ := ZFC.uniformize_formula_l I ctx.base.choice φ ρ (X := κ) (Y := κ)
    (fun i ik => (ctx.step ku ik).imp fun j v =>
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

end BoundStages

end InfinitaryCombinatorics.Jensen.Morass

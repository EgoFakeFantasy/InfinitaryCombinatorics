import MatrixFactorOrder
import YesMetaZFC.Model.Forcing.TwoStep.Generic.Composition

/-! Relative iterands give a complete inclusion of the two-step orders. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {W' C' J' : M.Domain}
variable (sq : Square M B R D V b A T P S W W' C J C' J')
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
include Z sq
variable (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b)
variable (big : Forces_d M D V D (preord_m .newest (.bound 1)) (ord_env_l M P S) b)
include pre big onto

/-- Restrict a two-step generic by first decomposing it. Pull back
the second generic *over* the first restriction and reassemble.
Equality of filters matters because names may have many codes. -/
theoremₛ Square.restrict (gen : Generic_d M C' J' C' Ω) :
    Generic_d M C J C (fun x => M.mem x C ∧ Ω x) := by
  have lo := two_step_order_l sq.lo zf sq.left sq.nt pre
  have hi := two_step_order_l sq.hi zf sq.right sq.ns big
  let U := First_generic_d M D V Ω
  let E := extension_l M zf D V D U
  let F := fun q => M.mem q B ∧ U q
  obtain_dep ⟨g,Q,K,N,vq,vk,rel,_,h,_⟩ := two_step_factors_l sq.hi zf sq.right hi sq.ns big gen
  have same (x y : E.Domain) (hx : x ∈ Q) (hy : y ∈ Q) :
      Entry_d E x y N ↔ Entry_d E x y K :=
    ⟨fun t => ((rel x y).mp t).2.2,fun t => (rel x y).mpr ⟨hx,hy,t⟩⟩
  let H := Second_generic_d M zf D V D U Ω Q K
  have gh := (generic_order_l same H).mp h
  obtain_dep ⟨ι,inc⟩ := model Z sq.lo sq.hi sq.sub g
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := F)
    (show Name_d M B A from ⟨W,sq.left.root,sq.left.closed⟩)
  obtain_dep ⟨t,vt⟩ := name_value_l (R := R) (z := B) (U := F) sq.nt
  obtain_dep ⟨c,gc⟩ := gen.inhabited
  obtain_dep ⟨p,r,key,_,pb,_⟩ := (sq.right.conditions c).mp (gen.proper c gc).1
  have fb : F b := ⟨sq.left.base,sq.right.base,c,p,r,gc,key,pb.2.2⟩
  have ord := two_step_preord_l sq.lo zf inc.generic va vt fb pre
  have smallH := Relative.generic inc.zfc (preserves_zfc_l sq.hi Z g) ι inc.full ord
    (read_extension Z sq.hi g sq.ext inc va vt vq vk).1 gh
  have composed := (two_step_compose_l sq.lo zf inc.generic sq.left lo fb va vt smallH).1
  let H₀ := fun x => x ∈ a ∧ H (ι x)
  suffices eq : Compose_generic_d M B R B C F H₀ = fun x => M.mem x C ∧ Ω x by
    rw [← eq]
    exact composed
  funext x
  apply propext
  have recovered := two_step_recover_l sq.hi zf sq.right hi gen vq vk x
  constructor
  · rintro ⟨hx,q,s,y,tag,fq,vy,_,hy⟩
    exact ⟨hx,recovered.mpr ⟨sq.conditions Z enum onto x hx,q,s,ι y,tag,fq.2,inc.names _ _ vy,hy⟩⟩
  rintro ⟨hx,gx⟩
  obtain_dep ⟨_,q,s,v,tag,uq,vv,hv⟩ := recovered.mp gx
  obtain ⟨sw,qb,ms⟩ := (two_step_mem_l sq.left tag).mp hx
  have fq : F q := ⟨qb.1,uq⟩
  obtain_dep ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := F)
    (show Name_d M B s from ⟨W,sw,sq.left.closed⟩)
  have hy := (qval_mem_forcing_l sq.lo zf inc.generic vy va).mp ⟨q,fq,ms⟩
  have eq := qval_unique_l vv (inc.names _ _ vy)
  exact ⟨hx,q,s,y,tag,fq,vy,hy,eq ▸ hv⟩

/-- The successor step of the coherence theorem. No completeness
hypothesis on the two-step posets is required. -/
theoremₛ Square.complete : Complete_d M C J C' J' :=
  of_filters Z enum onto (two_step_order_l sq.hi zf sq.right sq.ns big)
    (sq.conditions Z enum onto) (fun _ hx _ hy => sq.relation Z enum onto hx hy)
    (fun _ gen => sq.restrict Z enum onto pre big gen)

end Matrix
end InfinitaryCombinatorics.CountableSupport

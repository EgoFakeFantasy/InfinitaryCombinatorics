import SacksProperty
import Formalizations.CHBracket.AlternatingSteps
import Formalizations.CHBracket.AlternatingExtension

/-!
# Exact decomposition of a successor row in the mixed iteration

Both the order and the names of the original ground sets are preserved
by the isomorphism. We use the two-step factorization also at collapse
coordinates.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

variable {γ α β B R C T D V : S.Domain} {U : S.Domain → Prop}
local notation "cut" => (fun p => S.mem p B ∧ U p)
local notation "early" => P.ext B R (fun p => S.mem p B ∧ U p)
local notation "late" => P.ext D V U

theorem alternative (s : S.SuccessorOf β α) (h : P.Row α B R) (l : P.Row β D V) :
    P.TreeStep α B R D V ∨ ∃ Y, Row_coll_d I P.ω P.X Y α B R P.b D V := by
  obtain ⟨F,G,f,a,o,n⟩ := P.successor_step s l
  by_cases e : ∃ Y, Target_d I β Y
  · obtain ⟨Y,i,γ,d,k,y⟩ := e
    obtain rfl := Structure.SuccessorOf.predecessor_eq P.z.1 (o.mem s.predecessor_mem) s d
    exact .inr ⟨Y,P.collapse k y s h l⟩
  have r := (tree_iff P.z _ _ _ _ _ _ _ _ e).mp n
  obtain ⟨i,C,T,A,L,t,v,c,w,q,b⟩ := (successor_denote P.z _ _ _ _ _ _ _ _).mp r
  obtain rfl := Structure.SuccessorOf.predecessor_eq P.z.1 (o.mem s.predecessor_mem) s v
  obtain ⟨rfl,rfl⟩ := P.unique h (show P.Row α C T from
    ⟨((f.2 α C).mp c).2,((a.2 α T).mp w).2⟩)
  exact .inl ⟨A,L,t,q,b⟩

theorem decompose {A L u} (s : S.SuccessorOf β α) (h : P.Row α B R) (l : P.Row β D V)
    (step : Row_next_d S α B R P.b A L u D V) (nt : Name_d S B L)
    (pre : Forces_d S B R B (preord_m .newest (.bound 1)) (ord_env_l S A L) P.b)
    (gen : Generic_d S D V D U) :
    ∃ (_ : Generic_d S B R B cut) (e : S.Domain → (early).Domain)
      (m : P.Ground B R cut e) (Q J : (early).Domain) (H : (early).Domain → Prop),
      Qval_d S B R B cut A Q ∧ Qval_d S B R B cut L J ∧ Generic_d early Q J Q H ∧
      Miso_over_d late (extension_l early (ZFC.models_zf_l m.zfc) Q J Q H)
        (Gval_d S D V D U) (fun x => Gval_d early Q J Q H (e x)) := by
  have z := ZFC.models_zf_l P.z
  have st := (P.stable h).1
  have r := (P.stable l).1.order
  have link := P.linked h l (fun _ a => (s _).mpr (.inl a))
  obtain ⟨_,_,_,_,two,repr⟩ := step
  obtain ⟨F,bij,edge,ord⟩ := row_repr_map_l z two st.rows repr
  have O := row_repr_order_l z two st.rows repr r
  have pull := repr_generic P.z O r bij ord gen
  obtain ⟨p,hp⟩ := gen.inhabited
  have iso := (repr_reg P.z r bij ord).dense_ground_l z O r bij.1.1.1.2 gen hp (by
    intro q hq
    obtain ⟨c,_,cq⟩ := bij.2 q hq.1
    exact ⟨c,q,cq,r.refl q hq.1⟩)
  have data := two_step_factors_over_l st.order z two O nt pre pull
  dsimp only at data
  rw [first_eq P.z st.order link two bij edge gen] at data
  obtain ⟨g,_,Q,J,J',vq,vj,rel,_,hg,j,chk,_,_,over⟩ := data
  obtain ⟨e,m⟩ := P.ground h g
  have eq : j = e := by
    funext x
    obtain ⟨t,w,_⟩ := zf_check_l S z st.base x
    exact qval_unique_l (chk x t w) (m.checks x t w)
  subst j
  have same (x y : (early).Domain) (hx : x ∈ Q) (hy : y ∈ Q) :
      Entry_d early x y J' ↔ Entry_d early x y J :=
    ⟨fun a => ((rel x y).mp a).2.2,fun a => (rel x y).mpr ⟨hx,hy,a⟩⟩
  let H := Second_generic_d S z B R B cut (Pull_generic_d S F U) Q J
  have back := extension_order_congr_l (z := Q) (G := H) (ZFC.models_zf_l m.zfc) same
  exact ⟨g,e,m,Q,J,H,vq,vj,(generic_order_l same H).mp hg,
    (iso.symm_l.trans_l over).trans_l (back.comp_l e)⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

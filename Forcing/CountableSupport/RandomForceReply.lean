import RandomReplyName
import TraceExtension

/-! Forcing the factor answer under the given prefix master. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable {π : M.Domain}

/-- Interpret the new list in the lifted hull. The selected row's
last coordinate bounds all active candidates, even when the anchor
itself was only a mixed name over the prefix. -/
theoremₛ force_reply {φ : UnarySchema 2} {ρ : Env M 0}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (factor : Factor.{u} φ) (row : Row_stage_d M α B R b)
    (two : Two_step_d M B R B b A T L C S) (repr : Row_repr_d M α t C S D V)
    (raw : names (Definable.nameSchema φ) ρ B R b A T t)
    (master : Mstr_d M B R B N m) (keep : Master Z w b B R N E J x m)
    (lift : Hlift_d M w δ F G b χ I N ω v) (an : M.mem α N)
    (ad : M.mem α δ) (hb : ent α B F) (hr : ent α R G)
    (cw : Check_d M b w d) (nd : M.mem d N)
    (key : Six_d M a w D Q E J x) (ca : Check_d M b a c) (ng : Ng_name_d M B N μ)
    (data : Issued_d (M := M) kit ρ w b α B R t D V A T E J Q π h) (hn : M.mem h N)
    (quot : Row_quot_d pairs α B b D N K) (nt : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K)
    (sel : ∀ s p, Row_pick_d (M := M) α B R b t D N τ s p → Eq_force_d M B R B p u s)
    (valid : Valid Z w b B R D V Q N m τ θ)
    (env : ∀ i, Name_d M B ((replyEnv c π θ A T μ u).bound i))
    (link : Row_link_d pairs α B R D V) :
    Forces_d M B R B existsReply (replyEnv c π θ A T μ u) m := by
  apply forces_countable_l row.order zf enum onto existsReply
    (show existsReply.FreeClosed from ⟨⟨rfl,rfl⟩,replySchema.code.closed⟩) _ env master.1 master.2.1
  intro U gen gm η val
  have gb := gen.upward m b gm row.base (row.top m master.1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen gb
  obtain_dep ⟨I',Y,inner,mem⟩ := lifted_trace Z row gen master gm lift ad an hb hr e chk
  have ez := preserves_zfc_l row.order Z gen
  have va : Qval_d M B R B U A (η.bound 3) := val 3
  have vt : Qval_d M B R B U T (η.bound 2) := val 2
  have vu : Qval_d M B R B U u (η.bound 0) := val 0
  have vf : Qval_d M B R B U π (η.bound 5) := val 5
  have graph := wire_value Z row two repr data.1 gen e chk all inj va vf
  have order := (factor_law Z factor row gen gb raw va vt inner.1).1
  obtain_dep ⟨z,vz⟩ := name_value_l (R := R) (z := B) (U := U) data.2.1
  have tools := read_tools Z row ρ data gen gb ez e chk all va vt vf vz
  obtain_dep ⟨r,_,_,vr⟩ := read_quotient Z row link quot nt hit gen gm e chk
  obtain_dep ⟨r',a',s,rd,_,app,ga,eq,vs⟩ := row_select_value_l zf row two repr quot nt hit sel gen gm vr vu e chk
  have same := inj eq
  subst r'
  have bot : Suffix Z α B R t D U r (η.bound 0) := ⟨rd,a',s,ga,app,vs⟩
  have list := valid.2 U gen gm ez e chk r vr (η.bound 4) (val 4)
  obtain_dep ⟨W,seq⟩ := list.2.1
  have im {p D} : (extension_l M zf B R B U).mem (e p) (e D) ↔ M.mem p D :=
    image_member_l e inj all
  obtain_dep ⟨q,hq,le,ms,ans⟩ := respond ez order tools inner ((mem _).mpr ⟨d,nd,chk w d cw⟩)
    ((mem _).mpr ⟨h,hn,vz⟩) (keep U gen gm ez e chk Y mem) ((mem _).mpr list.1) seq (by
      intro p hp r v pr pv
      obtain ⟨d,hd,rfl⟩ := (all D p).mp hp
      exact suffix_unique Z row gen ((graph.2 d hd r).mp pr) ((graph.2 d hd v).mp pv)) (by
      intro i hi
      obtain ⟨n,hn,rfl⟩ := (all w i).mp hi
      obtain_dep ⟨p,H,l,hp,_,pr,hq,_,hl,trial⟩ := list.2.2 n hn
      obtain_dep ⟨v,hv⟩ := suffix_active Z row two repr link gen hp
      exact ⟨e p,e H,e l,v,im.mpr hp.1,im.mpr hq,im.mpr hl,(at_iff Z ez e all _ n p H l).mpr trial,
        (graph.2 p hp.1 v).mpr hv,suffix_member Z row two repr gen va hv,
        suffix_le Z row two repr gen vt hv bot pr⟩)
    (suffix_member Z row two repr gen va bot)
  have ec : η.bound 6 = e a := qval_unique_l (val 6) (chk a c ca)
  have hy : η.bound 1 = Y := ez.1.eq_of_same_members _ _ (fun z =>
    (ng_value_l row.order zf gen ng (val 1) z).trans (mem z).symm)
  refine (Formula.satisfies_exists_iff _ _).mpr ⟨q,(Formula.satisfies_conj_iff _ _ _).mpr
    ⟨(Formula.satisfies_mem_iff _ _ _).mpr hq,(reply_read ez (η.push q)).mpr ?_⟩⟩
  change (_ ∧ Mstr_d _ (η.bound 3) (η.bound 2) (η.bound 3) (η.bound 1) q) ∧
    ReplyKey_d _ (η.bound 6) (η.bound 5) (η.bound 4) (η.bound 3) (η.bound 2) (η.bound 1) q
  rw [ec,hy]
  exact ⟨⟨⟨hq,ms.2.1,le⟩,ms⟩,_,_,_,_,_,_,image_six e all key,ans⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport

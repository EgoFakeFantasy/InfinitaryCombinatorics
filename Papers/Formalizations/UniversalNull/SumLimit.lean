import Formalizations.UniversalNull.UnitInterval
import YesMetaZFC.SetTheory.Boolean.Filter

/-! The three readings for a disjoint join are simultaneous. This
gives the sum relation without any exchange of iterated limits. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {o d e N O : M.Domain}
open CantorMass

variable {c : M.Domain}

theoremₛ state_join (alg : Algebra_d pairs A R z) (state : State_d pairs A R z W)
    (hx : M.mem x A) (hy : M.mem y A) (join : BooleanZF.Join_d pairs A R x y c) :
    M.mem c W ↔ M.mem x W ∨ M.mem y W := by
  have ord := Birth.order Z alg
  obtain ⟨xc,yc⟩ := (join.2 c join.1).mp (ord.refl c join.1)
  refine ⟨fun cw => ?_,fun h => h.elim (fun xw => state.2.1 x xw c join.1 xc)
    (fun yw => state.2.1 y yw c join.1 yc)⟩
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨i,xi⟩ := alg.2.2.2.2.2.2 x hx
  obtain_dep ⟨j,yj⟩ := alg.2.2.2.2.2.2 y hy
  obtain_dep ⟨m,meet⟩ := alg.2.2.2.2.2.1 i xi.1 j yj.1
  have mw := (state.2.2.1 i xi.1 j yj.1 m meet).mpr
    ⟨(state.2.2.2 x hx i xi).mpr (fun h => no (.inl h)),
     (state.2.2.2 y hy j yj).mpr (fun h => no (.inr h))⟩
  obtain_dep ⟨l,neg⟩ := alg.2.2.2.2.2.2 m meet.1
  have disj a b (ha : M.mem a A) (ab : BooleanZF.Imp_d pairs A R a z b)
      (mb : ent m b R) : ent a l R := by
    apply (neg.2 a ha).mpr
    intro u cut
    exact (ab.2 m meet.1).mp mb u
      ⟨cut.1,fun v hv => (cut.2 v hv).trans and_comm⟩
  obtain ⟨mi,mj⟩ := BooleanZF.meet_bounds_d pairs ord meet
  have cl := (join.2 l neg.1).mpr ⟨disj x i hx xi mi,disj y j hy yj mj⟩
  exact (state.2.2.2 m meet.1 l neg).mp (state.2.1 c cw l neg.1 cl) mw

theoremₛ sum_limit (hw : M.IsOmega w) (alg : Algebra_d pairs A R z)
    (trials : Trials_d pairs w J I L) (panel : Panel_d pairs A R z J F)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (hx : M.mem x A) (hy : M.mem y A)
    (disj : BooleanZF.Meet_d pairs A R x y z) (join : BooleanZF.Join_d pairs A R x y c)
    (first : Limit_d pairs w H F x r) (second : Limit_d pairs w H F y s)
    (both : Limit_d pairs w H F c t) : RealSum_d pairs w r s t := by
  intro n i j k ni nj nk
  have hn := first.1.input_mem_of_pairMember ni
  obtain_dep ⟨U,hu,iu⟩ := first.2 n i ni
  obtain_dep ⟨V,hv,jv⟩ := second.2 n j nj
  obtain_dep ⟨E,he,ke⟩ := both.2 n k nk
  obtain_dep ⟨K,kh,ku,kv⟩ := ultra.1.2.2.2 U V hu hv
  obtain_dep ⟨D,hd,dk,de⟩ := common_trial ultra kh he
  obtain_dep ⟨X,cx,ax⟩ := iu D (ku D dk)
  obtain_dep ⟨Y,cy,ay⟩ := jv D (kv D dk)
  obtain_dep ⟨W,cw,aw⟩ := ke D de
  obtain_dep ⟨_,_,ff,states⟩ := panel
  have vote a b T (at' : ent a T F) : Vote_d M F b a ↔ M.mem b T := by
    exact ⟨fun ⟨P,ap,hp⟩ => (ff.1.2 a P T ap at') ▸ hp,fun h => ⟨T,at',h⟩⟩
  obtain ⟨sub,fin,has⟩ := trials.1 D hd
  refine ⟨D,X,Y,W,fin,has,fun a h => ((cw a).mp h).1,?_,?_,
    within Z hw hn ax,within Z hw hn ay,within Z hw hn aw⟩
  · intro a
    rw [cw a,cx a,cy a,← and_or_left]
    refine and_congr_right fun ad => ?_
    obtain_dep ⟨T,_,at'⟩ := ff.2.2 a (sub a ad)
    rw [vote a c T at',vote a x T at',vote a y T at']
    exact state_join Z alg (states a T at') hx hy join
  intro a ax' ay'
  obtain ⟨ad,vx⟩ := (cx a).mp ax'
  obtain_dep ⟨T,_,at'⟩ := ff.2.2 a (sub a ad)
  have state := states a T at'
  exact state.1.2.1 ((state.2.2.1 x hx y hy z disj).mpr
    ⟨(vote a x T at').mp vx,(vote a y T at').mp ((cy a).mp ay').2⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

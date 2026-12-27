import Formalizations.CHBracket.FactorDescend

/-!
# Reassembling two protected rows

The common earlier part may have been strengthened. The joined
condition has exactly the prescribed children and preserves an
additional splitting level.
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

variable {κ X Y A B R C Q : S.Domain}
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open CountableModels.SetForcing
namespace Transition
variable (J₀ : Transition S γ B R D V)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀
open Protected
variable {a' b' c' d' e' f' g' s' t' p' q' r' x' y' z' : S.Domain}
local notation "ez" => preserves_zfc_l J₀.start.order J₀.z

theorem guard_ascend (sacks : J₀.SacksFiber) (d : S.SuccessorOf n m)
    (l : J₀.Duo p q r) (f' : J₀.Cell y i p') (g' : J₀.Cell y j q') (v' : J₀.Cell y z r')
    (left : J₀.Guard m q q') (right : J₀.Guard m r r')
    (k : Cuts.Join_d (S := S) D V q' r' p') : J₀.Duo p' q' r' ∧ J₀.Guard n p p' := by
  obtain ⟨x,s,t,u,f,g,v⟩ := J₀.duo_read l
  obtain ⟨qq,a⟩ := (J₀.guard_iff g g').mp left
  obtain ⟨_,b⟩ := (J₀.guard_iff v v').mp right
  have yx := ((g'.order g).mp qq).1
  have join := J₀.join_values sacks g' v' f' k
  have both : ∀ U, ∀ gen : Generic_d S B R B U, U y →
      ∀ c e w h : (J₀.extension U).Domain,
        Qval_d S B R B U s c → Qval_d S B R B U i e →
        Qval_d S B R B U j w → Qval_d S B R B U z h →
        Canonical_d (pairing (ez gen)) e w h ∧
        Retain_d (pairing (ez gen)) (J₀.lift gen n) c e := by
    intro U gen gy c e w h vs vi vj vz
    have gx := gen.upward _ _ gy f.pre yx
    obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
    obtain ⟨W,X,L,hw,o⟩ := sacks _ gen _ _ vQ vT
    obtain ⟨a₀,vt⟩ := name_value_l (R := R) (z := B) (U := U) g.name
    obtain ⟨a₁,vu⟩ := name_value_l (R := R) (z := B) (U := U) v.name
    have hp := f.member gen gx vQ vs
    have fp := ((o.cond _).mp hp).1
    have fq := ((o.cond _).mp (g.member gen gx vQ vt)).1
    have fr := ((o.cond _).mp (v.member gen gx vQ vu)).1
    have kids := (canonical_at (ez gen) hw fp).mp
      ((J₀.duo_iff f g v).mp l U gen gx _ _ _ vs vt vu)
    have pair := ascend_join (ez gen) hw o hp (g'.member gen gy vQ vj) (v'.member gen gy vQ vz)
      (J₀.successor gen d) kids ((retain_at (ez gen) hw fq).mp (a U gen gy _ _ vt vj))
      ((retain_at (ez gen) hw fr).mp (b U gen gy _ _ vu vz))
      (join U gen gy _ _ _ _ _ vQ vT vj vz vi)
    exact ⟨⟨W,X,hw,fp.1,pair.1⟩,⟨W,X,hw,fp.1,pair.2⟩⟩
  refine ⟨(J₀.duo_iff f' g' v').mpr ?_,J₀.guard_intro sacks f f' yx ?_⟩
  · intro U gen gy e w h vi vj vz
    obtain ⟨c,vs⟩ := name_value_l (R := R) (z := B) (U := U) f.name
    exact (both U gen gy _ _ _ _ vs vi vj vz).1
  intro U gen gy c e vs vi
  obtain ⟨w,vj⟩ := name_value_l (R := R) (z := B) (U := U) g'.name
  obtain ⟨h,vz⟩ := name_value_l (R := R) (z := B) (U := U) v'.name
  exact (both U gen gy _ _ _ _ vs vi vj vz).2

theorem restore (sacks : J₀.SacksFiber) (d : S.SuccessorOf n m)
    (l : J₀.Duo p q r) (g' : J₀.Cell y j q') (v' : J₀.Cell y z r')
    (left : J₀.Guard m q q') (right : J₀.Guard m r r') :
    ∃ p', J₀.Duo p' q' r' ∧ J₀.Guard n p p' := by
  have j₀ := J₀.duo_join sacks l
  have ap : Apart_d (S := S) D V q' r' := by
    intro w hw wq wr
    exact j₀.1.2.2.1 _ hw (J₀.finish.trans _ _ _ hw g'.row left.1 wq left.2.2.1)
      (J₀.finish.trans _ _ _ hw v'.row right.1 wr right.2.2.1)
  obtain ⟨i,p',f',_,k⟩ := J₀.join_witness sacks g' v' ap
  exact ⟨p',J₀.guard_ascend sacks d l f' g' v' left right k⟩

theorem guard_succ (sacks : J₀.SacksFiber) (d : S.SuccessorOf n m)
    (l : J₀.Duo p q r) (k : J₀.Duo p' q' r') :
    J₀.Guard n p p' ↔ J₀.Guard m q q' ∧ J₀.Guard m r r' := by
  obtain ⟨x,s,t,u,f,g,h⟩ := J₀.duo_read k
  exact ⟨J₀.guard_descend sacks d l k,fun v =>
    (J₀.guard_ascend sacks d l f g h v.1 v.2 (J₀.duo_join sacks k)).2⟩

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

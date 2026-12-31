import Formalizations.CHBracket.GradeInterval
import Formalizations.CHBracket.FactorTests
import Formalizations.CHBracket.FactorLocal

/-!
# A preserved grade passes to the smaller interval

Only the prefix of the strongest row is required to force this comparison.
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

theorem guard_interval (sacks : J₀.SacksFiber) (hq : S.mem q D)
    (qp : Entry_d S q p V) (rq : Entry_d S r q V) (d : J₀.Guard m p r) :
    J₀.Guard m q r := by
  obtain ⟨x,s,f⟩ := J₀.read d.1
  obtain ⟨y,t,g⟩ := J₀.read hq
  obtain ⟨a,u,h⟩ := J₀.read d.2.1
  refine (J₀.guard_iff g h).mpr ⟨rq,?_⟩
  intro U gen ga e j vt vu
  have gy := gen.upward _ _ ga g.pre ((h.order g).mp rq).1
  have gx := gen.upward _ _ gy f.pre ((g.order f).mp qp).1
  obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
  obtain ⟨w,X,L,hw,o⟩ := sacks _ gen _ _ vQ vT
  obtain ⟨c,vs⟩ := name_value_l (R := R) (z := B) (U := U) f.name
  have fp := ((o.cond _).mp (f.member gen gx vQ vs)).1
  have k := (retain_at (ez gen) hw fp).mp
    (((J₀.guard_iff f h).mp d).2 _ gen ga _ _ vs vu)
  have en := ((o.edge _ _).mp (g.le f qp gen gy vT vt vs)).2.2
  have je := ((o.edge _ _).mp (h.le g rq gen ga vT vu vt)).2.2
  exact ⟨w,X,hw,fp.1,(Protected.interval (ez gen) hw fp k en je).2⟩

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

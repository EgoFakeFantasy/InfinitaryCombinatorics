import Formalizations.CHBracket.RowDecisions
import Formalizations.CHBracket.AlternatingExtension

/-!
# A ground cover for ranges of short functions

The conflict assertion uses only the graph name, so a single decision
protects all arguments. The ground cover can also be used for a short
list of indices of measure-one sets.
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

variable (lt : Inaccessible_d (pairing P.z) κ) (h : P.Row κ D V)
    (chain : Chain_d (pairing P.z) κ D V) (gen : Generic_d S D V D U)
    {e : S.Domain → (P.ext D V U).Domain} (m : P.Ground D V U e)
include lt h chain gen m

theorem cover {X Y} {F : (late).Domain} (small : SmallSet_d I κ X)
    (fn : (late).IsSetFunctionFromTo (pairing m.zfc) F (e X) (e Y)) :
    ∃ H, S.MemberSubset H Y ∧ SmallSet_d I κ H ∧
      ∀ x y, Entry_d late x y F → y ∈ e H := by
  have z := ZFC.models_zf_l P.z
  have O := (P.stable h).1.order
  have gb := P.base h gen
  obtain ⟨f,_,v⟩ := value_name_l F
  let ρ := ((((Definable.nilEnv D).push D).push V).push P.b).push f
  let ψ : UnarySchema 4 := {
    code := closedₛ conflict_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have defined : Defined_d S (Conflict_d (S := S) D V P.b f) :=
    ⟨4,ψ,ρ,fun p => readₛ conflict_sat_l P.z.1 (ρ.push p)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  have truth := value_truth_l O z gen gb e m.full m.checks v
  rcases generic_decide_l O z gen defined with ⟨p,gp,x,y,t,ne,u,a⟩ | ⟨p,gp,no⟩
  · exact (ne (m.inj (fn.1.2 (e x) (e y) (e t)
      ((truth x y).mp ⟨p,gp,u⟩) ((truth x t).mp ⟨p,gp,a⟩)))).elim
  obtain ⟨H,sub,size,bound⟩ := decision_union P.z O lt chain (gen.proper p gp).1 no small Y
  refine ⟨H,sub,size,fun x y xy => ?_⟩
  obtain ⟨a,ax,rfl⟩ := (m.full X x).mp (fn.input_mem_of_pairMember xy)
  obtain ⟨b,by',rfl⟩ := (m.full Y y).mp (fn.output_mem_of_pairMember xy)
  obtain ⟨q,gq,w⟩ := (truth a b).mpr xy
  obtain ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  have hr := gen.proper r gr
  exact (image_member_l e m.inj m.full).mpr (bound a b r ax by'
    ⟨⟨hr.1,hr.2,rp⟩,value_lower_l O P.b f a b q r (gen.proper q gq).1 ⟨hr.1,hr.2,rq⟩ w⟩)

theorem bounded {μ} {F : (late).Domain} (i : S.mem μ κ)
    (fn : (late).IsSetFunctionFromTo (pairing m.zfc) F (e μ) (e κ)) :
    ∃ β, S.mem β κ ∧ ∀ x y, Entry_d late x y F → y ∈ e β := by
  obtain ⟨_,sub,⟨_,t,b⟩,c⟩ := P.cover lt h chain gen m (SmallSet_d.ordinal P.z i) fn
  obtain ⟨β,k,l⟩ := regular_cut P.z lt.2.1 t sub b
  refine ⟨β,k,fun x y xy => ?_⟩
  obtain ⟨r,a,rfl⟩ := (m.full _ _).mp (c x y xy)
  exact (image_member_l e m.inj m.full).mpr (l r a)

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

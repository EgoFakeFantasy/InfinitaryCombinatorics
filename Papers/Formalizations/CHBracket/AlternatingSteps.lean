import Formalizations.CHBracket.AlternatingHistory

/-!
# Reading both actual successor rows

First recover the three names and the two-step order at the Sacks
coordinate. The next row uses the canonical collapse names over this
new order, with target γ+1. These conclusions concern arbitrary entries
of a single history, so they can be used with any final generic.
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

def TreeStep (α B R D V : S.Domain) :=
  ∃ A T t, names (Definable.nameSchema Sacks.formula) (Definable.nilEnv P.ω) B R P.b A T t ∧
    Row_next_d S α B R P.b A T t D V

theorem sacks {γ α β B R D V} (e : Oc_tag_d I 0 γ α)
    (d : S.SuccessorOf β α) (h : P.Row α B R) (g : P.Row β D V) :
    P.TreeStep α B R D V := by
  obtain ⟨F,G,f,a,o,n⟩ := P.successor_step d g
  have r := (tree_iff P.z _ _ _ _ _ _ _ _ (first P.z o e d)).mp n
  obtain ⟨i,C,T,A,L,t,s,c,l,q,b⟩ := (successor_denote P.z _ _ _ _ _ _ _ _).mp r
  have eq := Structure.SuccessorOf.predecessor_eq P.z.1 (o.mem d.predecessor_mem) d s
  subst i
  obtain ⟨rfl,rfl⟩ := P.unique h (show P.Row α C T from
    ⟨((f.2 α C).mp c).2,((a.2 α T).mp l).2⟩)
  exact ⟨A,L,t,q,b⟩

theorem collapse {γ β δ Y D V C T} (e : Oc_tag_d I 1 γ β) (y : S.SuccessorOf Y γ)
    (d : S.SuccessorOf δ β) (h : P.Row β D V) (g : P.Row δ C T) :
    Row_coll_d I P.ω P.X Y β D V P.b C T := by
  obtain ⟨F,G,f,a,o,n⟩ := P.successor_step d g
  have r := (collapse_iff P.z _ _ _ _ _ _ _ _ o (show Target_d I δ Y from ⟨β,γ,d,e,y⟩)).mp n
  obtain ⟨i,B,R,s,c,l,q⟩ := (coll_rule_denote_l I P.z.1 _ _ _ _ _ _ _).mp r
  have eq := Structure.SuccessorOf.predecessor_eq P.z.1 (o.mem d.predecessor_mem) d s
  subst i
  obtain ⟨rfl,rfl⟩ := P.unique h (show P.Row β B R from
    ⟨((f.2 β B).mp c).2,((a.2 β R).mp l).2⟩)
  exact q

theorem block {γ} (lim : S.IsLimitOrdinal κ) (i : S.mem γ κ) :
    ∃ α β δ Y B R D V C T, S.mem δ κ ∧ Oc_tag_d I 0 γ α ∧ S.SuccessorOf β α ∧
      Oc_tag_d I 1 γ β ∧ S.SuccessorOf δ β ∧ S.SuccessorOf Y γ ∧ P.Row α B R ∧
      P.Row β D V ∧ P.Row δ C T ∧ P.TreeStep α B R D V ∧
      Row_coll_d I P.ω P.X Y β D V P.b C T := by
  obtain ⟨α,β,δ,Y,u,e,s,a,d,y,_,_⟩ := coordinates P.z P.hw lim i
  have j := (P.next δ).mpr (.inl u)
  have k := P.it.1.conditions.1.transitive.memberSubset j β d.predecessor_mem
  obtain ⟨B,R,h⟩ := P.row (P.it.1.conditions.1.transitive.memberSubset k α s.predecessor_mem)
  obtain ⟨D,V,g⟩ := P.row k
  obtain ⟨C,T,r⟩ := P.row j
  exact ⟨α,β,δ,Y,B,R,D,V,C,T,u,e,s,a,d,y,h,g,r,P.sacks e s h g,P.collapse a y d g r⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

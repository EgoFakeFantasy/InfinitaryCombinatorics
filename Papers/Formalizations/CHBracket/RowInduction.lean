import Formalizations.CHBracket.RowFactorBounds
import Formalizations.CHBracket.RowLimitBound

/-!
# Internal induction on the strict prefixes

Both successors are handled by the same comparison lemma. The induction
predicate only mentions sets, relations and cardinal comparisons of the
ground. In particular the external enumeration is not a parameter of
the predicate.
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

variable (count : CountableModels.SetForcing.Enumerated S)
include count

theorem successor_few {α β B R D V} (lt : Inaccessible_d I κ)
    (s : S.SuccessorOf β α) (j : S.mem β κ)
    (h : P.Row α B R) (g : P.Row β D V) (few : Few_d I κ B R) :
    Few_d I κ D V := by
  have z := ZFC.models_zf_l P.z
  have lim := lt.2.1.isLimitOrdinal
  have i := P.ordinal.transitive _ j _ s.predecessor_mem
  obtain ⟨γ,e | e⟩ := parity P.z (P.ordinal.mem i)
  · obtain ⟨A,T,t,step,_,raw⟩ := P.tree_names h (P.sacks e s h g)
    have nt := ((Definable.decode P.z Sacks.formula _ _ _ _ _ _ _).mp raw).1
    obtain ⟨L,seq⟩ := ZF.fseq_space_exists_l I z P.hw P.ω
    have w := P.omega_lt lt
    obtain ⟨μ,u,inf,a,_⟩ := ZF.common_cardinal_l I z P.ordinal w w w
    exact P.next_few count lt h g few step nt (P.tree_bound h raw seq)
      ⟨μ,u,ZF.fseq_bound_l I z P.hw inf a seq⟩
  · obtain ⟨Y,y⟩ := KP.exists_successor (ZF.modelsKP z) γ
    have m := P.ordinal.transitive _ i _ (Oc_tag_d.lt_l I z e)
    have u := oc_succ_in_lim_l (ZF.modelsKP z) lim m y
    obtain ⟨w,x,v,A,T,t,hw,hx,hy,hn,step⟩ := P.collapse e y s h g
    obtain ⟨L,prod⟩ := ZF.exists_cartesianProduct z I P.X Y
    exact P.next_few count lt h g few step hn.1.2.1 (P.collapse_bound h hw hx hy hn prod)
      (SmallSet_d.product P.z lt (SmallSet_d.ordinal P.z (P.first_lt lt))
        (SmallSet_d.ordinal P.z u) prod)

theorem short_rows (lt : Inaccessible_d I κ) : P.ShortRows κ := by
  have z := ZFC.models_zf_l P.z
  let η := (((Definable.nilEnv κ).push κ).push P.F).push P.G
  let ψ : UnarySchema 3 := {
    code := closedₛ fewAt_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i : ψ.denote η i ↔ FewAt_d I κ P.F P.G i :=
    readₛ fewAt_sat_l I P.z.1 (η.push i) (.bound 3) (.bound 2) (.bound 1) .newest
  intro α a
  apply (read α).mp
  apply (P.ordinal.mem a).inductionWithin (ψ.denote η)
  · obtain ⟨C,h⟩ := ZF.separation_exists_d z ψ.neg η α
    exact ⟨C,fun i => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using h i⟩
  intro i o le ih
  have k := le.elim (fun eq => eq.symm ▸ a) (fun t => P.ordinal.transitive _ a _ t)
  have prev : P.ShortRows i := fun j ji => (read j).mp (ih j ji)
  apply (read i).mpr
  intro B R hb hr
  have h : P.Row i B R := ⟨hb,hr⟩
  obtain ⟨F,G,_,cut,_,act⟩ := row_iteration_step_l z P.hw
    (proper_rule P.z P.hw P.X).1 P.it hb hr
  rcases act with ⟨⟨j,s⟩,_⟩ | lim
  · obtain ⟨C,T,g⟩ := P.row (P.it.1.conditions.1.transitive _ (P.index h) _ s.predecessor_mem)
    exact P.successor_few count lt s k g h (prev j s.predecessor_mem C T g.1 g.2)
  · exact P.limit_few lt h k prev cut lim

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

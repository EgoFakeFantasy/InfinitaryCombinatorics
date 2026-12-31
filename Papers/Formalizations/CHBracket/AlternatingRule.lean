import BinaryProper
import YesMetaZFC.Model.Forcing.Collapse.Iteration
import YesMetaZFC.SetTheory.Ord.Code.Parity
import Formalizations.CHBracket.GroundEntries
import Formalizations.CHBracket.RelativeBase

/-!
# The two successive forcings at a stage of the paper

The input to the row recursion is the successor of the coordinate.
The collapse at coordinate 2γ+1 uses the old sets ω₁ and γ+1,
with a fresh name for its conditions in that intermediate model.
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

variable (I : kpair_convention_l.Interpretation S) (K : S.Models KP) in
set_predicate Target_d / target_m (δ Y) in S using I, K :=
  ⟪∃ α γ, Formula.satisfies_isSuccessor_iff(δ,α) ∧ oc_tag_sat_l[1] (γ,α) ∧
    Formula.satisfies_isSuccessor_iff(Y,γ)⟫

variable (I : kpair_convention_l.Interpretation S) (K : S.Models KP) (H : BinarySchema 4) in
set_predicate Step_d / step_m (ω X δ F G b D V) in S using I, K, K.1, H :=
  ⟪((¬ ∃ Y, Target_d(δ,Y)) ∧ binary_pred_anchor_l(rowₛ[b,G,F,δ],D,V,ω)) ∨
    ∃ Y, Target_d(δ,Y) ∧ coll_rule_sat_l(ω,X,Y,δ,F,G,b,D,V)⟫

def tree : BinarySchema 4 := successor (Definable.nameSchema Sacks.formula)

def rule : BinarySchema 6 := {
  code := closedₛ step_m tree (.bound 7) (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest }

def env (ω X : S.Domain) : Env S 2 := ((Definable.nilEnv ω).push ω).push X

def triple (ω X Y : S.Domain) : Env S 3 := (env ω X).push Y

include Z
theoremₛ denote (ω X δ F G b D V : S.Domain) :
    rule.denote (row_rule_env_l (env ω X) δ F G b) D V ↔
      Step_d pairs tree ω X δ F G b D V := by
  simp only [rule, schema_read]
  balance [step_sat_l, kp]

theoremₛ target_unique {δ Y Y' : S.Domain} (o : S.IsOrdinal δ)
    (t : Target_d pairs δ Y) (t' : Target_d pairs δ Y') : Y = Y' := by
  obtain ⟨α,γ,d,e,s⟩ := t
  obtain ⟨β,η,c,f,r⟩ := t'
  have eq := Structure.SuccessorOf.predecessor_eq Z.1 (o.mem d.predecessor_mem) d c
  subst β
  have eq := (Oc_tag_d.injective_l zf pairs e f).2
  subst η
  exact Structure.SuccessorOf.eq Z.1 s r


theoremₛ tree_iff (ω X δ F G b D V : S.Domain) (h : ¬ ∃ Y, Target_d pairs δ Y) :
    rule.denote (row_rule_env_l (env ω X) δ F G b) D V ↔
      tree.denote (row_rule_env_l (Definable.nilEnv ω) δ F G b) D V := by
  have eq : (⟨Surface.sp_cons b (Surface.sp_cons G (Surface.sp_cons F
      (Surface.sp_cons δ Fin.elim0))),fun _ => ω⟩ : Env S 4) =
        row_rule_env_l (Definable.nilEnv ω) δ F G b := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => Fin.elim0 i))))), rfl⟩
  rw [denote Z, Step_d, ← eq]
  exact ⟨fun p => p.elim And.right (fun ⟨Y,t,_⟩ => (h ⟨Y,t⟩).elim),
    fun p => .inl ⟨h,p⟩⟩

theoremₛ collapse_iff (ω X δ F G b D V : S.Domain) {Y} (o : S.IsOrdinal δ)
    (h : Target_d pairs δ Y) :
    rule.denote (row_rule_env_l (env ω X) δ F G b) D V ↔
      coll_rule_s.denote (row_rule_env_l (triple ω X Y) δ F G b) D V := by
  rw [denote Z, coll_rule_denote_l pairs Z.1]
  constructor
  · rintro (⟨a,_⟩ | ⟨Y',t,d⟩)
    · exact (a ⟨Y,h⟩).elim
    · have eq := target_unique Z o t h
      subst Y'
      exact d
  · exact fun d => .inr ⟨Y,h,d⟩

theoremₛ split {ω} (hw : S.IsOmega ω) (X δ F G b : S.Domain) (o : S.IsOrdinal δ) :
    ∃ (n : ℕ) (ψ : BinarySchema (n+4)) (ρ : Env S n),
      Row_rule_d pairs true ω ψ ρ ∧ Row_pr_rule_d pairs ψ ρ ∧
      ∀ D V, rule.denote (row_rule_env_l (env ω X) δ F G b) D V ↔
        ψ.denote (row_rule_env_l ρ δ F G b) D V := by
  by_cases h : ∃ Y, Target_d pairs δ Y
  · obtain ⟨Y,t⟩ := h
    exact ⟨3,coll_rule_s,triple ω X Y,collapse_rule_l Z (triple ω X Y) hw true,collapse_rule_pr_l Z (triple ω X Y) hw,
      fun D V => collapse_iff Z ω X δ F G b D V o t⟩
  · obtain ⟨r,p⟩ := rules Z hw (Definable.factor Z _ Sacks.presentation.projections
      (Definable.nilEnv ω))
    exact ⟨0,tree,Definable.nilEnv ω,r,p,fun D V => tree_iff Z ω X δ F G b D V h⟩

theoremₛ proper_rule {ω} (hw : S.IsOmega ω) (X : S.Domain) :
    Row_rule_d pairs true ω rule (env ω X) ∧ Row_pr_rule_d pairs rule (env ω X) := by
  constructor
  · intro δ F G b sys supp isSucc
    obtain ⟨_,_,_,r,_,e⟩ := split Z hw X δ F G b sys.conditions.1
    obtain ⟨D,V,d,ext,uniq⟩ := r δ F G b sys supp isSucc
    exact ⟨D,V,(e D V).mpr d,ext,fun C T h => uniq C T ((e C T).mp h)⟩
  · intro δ F G b D V sys isSucc d
    obtain ⟨_,_,_,_,p,e⟩ := split Z hw X δ F G b sys.conditions.1
    exact p δ F G b D V sys isSucc ((e D V).mp d)

end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

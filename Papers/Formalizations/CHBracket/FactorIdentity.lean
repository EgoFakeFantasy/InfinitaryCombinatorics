import Formalizations.CHBracket.FactorCover

/-!
# Recovering the canonical factor from the history

The top name used by the new formulas is determined by the existing
recursion. No additional choice of names is required to describe the
relations at all Sacks indices by a single formula of the ground model.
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
variable {P : Run S κ}
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))
open CountableModels.SetForcing
variable {p' q' r' x' y' z' : S.Domain}

section
variable (J₀ : kpair_convention_l.Interpretation S)
set_predicate TreeTop_d / treeTop_m (B R t) in S using J₀ :=
  ⟪∃ A T, Definable.codes_sat_l[Sacks.formula] (B,R,A,T,t)⟫

set_predicate Layer_d / treeLayer_m (F G i j B R D V t) in S using J₀ :=
  ⟪Formula.satisfies_isSuccessor_iff(j,i) ∧ entry_sat_l(i,B,F) ∧ entry_sat_l(i,R,G) ∧
    entry_sat_l(j,D,F) ∧ entry_sat_l(j,V,G) ∧ treeTop_sat_l(B,R,t)⟫

end

include Z in
theoremₛ raw_iff {φ : UnarySchema 2} :
    names (Definable.nameSchema φ) (Definable.nilEnv w) B R b A T t ↔
      Definable.Codes_d φ pairs B R A T t := by
  simp only [names, Definable.nameSchema, schema_eval, Definable.codes_sat_l φ pairs Z.1]
  rfl

theorem top_unique (l : P.Row i B R) (u : TreeTop_d I B R s) (v : TreeTop_d I B R t) :
    s = t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,uniq⟩ := Definable.ordered_factor P.z _ Sacks.ordered
    (Definable.nilEnv P.ω) i B R P.b (P.stable l).1
  obtain ⟨A,T,a⟩ := u
  obtain ⟨E,H,b⟩ := v
  exact (uniq _ _ _ ((raw_iff P.z).mpr a)).2.2.trans
    (uniq _ _ _ ((raw_iff P.z).mpr b)).2.2.symm

theorem layer_unique (P : Run S κ)
    (l : Layer_d I P.F P.G i j B R D V t)
    (u : Layer_d I P.F P.G i δ X Y E H s) :
    j = δ ∧ B = X ∧ R = Y ∧ D = E ∧ V = H ∧ t = s := by
  obtain ⟨d,hb,hr,hd,hv,ht⟩ := l
  obtain ⟨e,hx,hy,he,hh,hs⟩ := u
  have eq := P.z.1.eq_of_same_members j δ fun k => (d _).trans (e _).symm
  subst δ
  have b : P.Row i B R := ⟨hb,hr⟩
  obtain ⟨rfl,rfl⟩ := P.unique b (show P.Row i X Y from ⟨hx,hy⟩)
  obtain ⟨rfl,rfl⟩ := P.unique (show P.Row j D V from ⟨hd,hv⟩)
    (show P.Row j E H from ⟨he,hh⟩)
  exact ⟨rfl,rfl,rfl,rfl,rfl,top_unique b ht hs⟩

theorem layer (count : Enumerated S) (b₀ : P.Row i B R) (d : P.Row j D V)
    (succ : S.SuccessorOf j i) (step : P.TreeStep i B R D V) :
    ∃ J₀ : Transition S i B R D V, J₀.SacksFiber ∧ J₀.b = P.b ∧
      Layer_d I P.F P.G i j B R D V J₀.t := by
  obtain ⟨J₀,v,h,w⟩ := named_tree_transition count b₀ d succ step
  exact ⟨J₀,v,h,succ,b₀.1,b₀.2,d.1,d.2,J₀.A,J₀.T,(raw_iff P.z).mp w⟩

end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

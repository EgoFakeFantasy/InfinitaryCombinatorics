import Formalizations.CHBracket.AlternatingSteps
import Formalizations.CHBracket.LargeModels

/-!
# A ZFC derivation of the mixed iteration at every ordinal length

The support flag and the two-parameter successor schema are part of
the sentence. The old domain of the collapse is the Hartogs number of ω.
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

def history : BinarySchema 5 := row_iteration_s rule true

variable (I : kpair_convention_l.Interpretation S) (H : BinarySchema 5) in
set_predicate Rows_d / rows_m (κ ω X δ b F G D V) in S using I, H :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ hartogs_sat_l(X,ω) ∧
    Formula.satisfies_isSuccessor_iff(δ,κ) ∧
    binary_pred_anchor_l(rowₛ[δ,b,ω,X,ω],F,G,ω) ∧
    entry_sat_l(κ,D,F) ∧ entry_sat_l(κ,V,G) ∧ row_stage_sat_l(κ,D,V,b) ∧
    ∀ i A T, entry_sat_l(i,A,F) → entry_sat_l(i,T,G) → proper_sat_l(ω,A,T,A)⟫

variable (I : kpair_convention_l.Interpretation S) (H : BinarySchema 5) in
set_predicate AllRows_d / allRows_m () bound in S using I, H :=
  ⟪∀ κ, Formula.satisfies_isOrdinal_iff(κ) → ∃ ω X δ b F G D V, Rows_d(κ,ω,X,δ,b,F,G,D,V)⟫

def allRows : Sentence := ⟨allRows_m history,allRows_m_freeClosed _⟩

theoremₛ history_iff (ω X δ b F G : S.Domain) :
    history.denote (⟨Surface.sp_cons δ (Surface.sp_cons b (Surface.sp_cons ω
      (Surface.sp_cons X (Surface.sp_cons ω Fin.elim0)))),fun _ => ω⟩ : Env S 5) F G ↔
      Row_iteration_d pairs true ω b rule (env ω X) δ F G := by
  have eq : (⟨Surface.sp_cons δ (Surface.sp_cons b (Surface.sp_cons ω
      (Surface.sp_cons X (Surface.sp_cons ω Fin.elim0)))),fun _ => ω⟩ : Env S 5) =
      (row_op_env_l (env ω X) ω b).push δ := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))),rfl⟩
  rw [eq]
  exact row_iteration_denote_l pairs Z.1 _ _ _ _ _ _ _ _

theoremₛ record {κ D V} (P : Run S κ) (h : P.Row κ D V) :
    Rows_d pairs history κ P.ω P.X P.δ P.b P.F P.G D V :=
  ⟨P.hw,P.one,P.next,(history_iff Z _ _ _ _ _ _).mpr P.it,h.1,h.2,(P.stable h).1,
    fun _ _ _ hb hr => (P.stable ⟨hb,hr⟩).2⟩

include Z in
theoremₛ realizes : S.SatisfiesSentence allRows := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (allRows_sat_l pairs history Z.1 (⟨Fin.elim0,f⟩ : Env S 0)).mpr
  intro κ o
  obtain ⟨P⟩ := build Z o
  obtain ⟨D,V,h⟩ := P.last
  exact ⟨P.ω,P.X,P.δ,P.b,P.F,P.G,D,V,record Z P h⟩

theorem derives_rows : Derives ZFC allRows :=
  Object.LargeModels.complete (.zf .extensionality) fun _ z => realizes z

end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

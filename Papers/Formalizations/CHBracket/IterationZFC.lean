import Formalizations.CHBracket.RowSentence
import Formalizations.CHBracket.AlternatingDerivation

/-!
# The mixed iteration theorem in the pure language of membership

At each inaccessible length a proper mixed history exists. Every such
history has small strict prefixes modulo equivalence, satisfies the
chain condition at the length and forces the paper's continuum sentence.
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

open Object CountableModels.SetForcing

variable (I : kpair_convention_l.Interpretation S) (H : BinarySchema 5) in
set_predicate Iteration_d / iteration_m () bound in S using I, H :=
  ⟪∀ k, inaccessible_sat_l(k) →
    (∃ w X δ b F G D V, Rows_d(k,w,X,δ,b,F,G,D,V)) ∧
    ∀ w X δ b F G D V, Rows_d(k,w,X,δ,b,F,G,D,V) →
      (∀ i ∈ k, fewAt_sat_l(k,F,G,i)) ∧ chain_sat_l(k,D,V) ∧
        witnessOrder_sat_l[continuumTwo] (D,V)⟫

def iteration : Sentence := ⟨iteration_m history,iteration_m_freeClosed _⟩

include Z in
theoremₛ iteration_in (count : Enumerated S) : S.SatisfiesSentence iteration := by
  rw [at_env _ S.nonempty.some]
  apply (iteration_sat_l pairs history Z.1 _).mpr
  intro k high
  constructor
  · obtain ⟨P⟩ := build Z high.2.1.1.1
    obtain ⟨D,V,h⟩ := P.last
    exact ⟨P.ω,P.X,P.δ,P.b,P.F,P.G,D,V,record Z P h⟩
  rintro w X δ b F G D V ⟨hw,one,s,r,hD,hV,_⟩
  let P : Run S k := ⟨Z,w,X,δ,b,F,G,hw,one,s,(history_iff Z _ _ _ _ _ _).mp r⟩
  have h : P.Row k D V := ⟨hD,hV⟩
  exact ⟨P.short_rows count high,fun _ => P.chain count high h,P.forces_continuum count high h⟩

theorem derives_iteration : Derives ZFC iteration :=
  derive_countable (.zf .extensionality) fun _ z => iteration_in z

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))
variable {D V : S.Domain} {U : S.Domain → Prop}

/-- No external enumeration needed. -/
theorem unrestricted (lt : Inaccessible_d I κ) (h : P.Row κ D V) :
    P.ShortRows κ ∧ Chain_d I κ D V ∧ Witness_d (M := S) continuumTwo D V := by
  have r := FirstOrderSemantics.sound_l P.z derives_iteration
  rw [at_env _ P.ω] at r
  have it := (iteration_sat_l I history P.z.1 _).mp r
  exact (it κ lt).2 P.ω P.X P.δ P.b P.F P.G D V (record P.z P h)

theorem every_generic (lt : Inaccessible_d I κ) (h : P.Row κ D V)
    (gen : Generic_d S D V D U) {e} (m : P.Ground D V U e) :
    (P.ext D V U).IsRegularCardinal (pairing m.zfc) (e κ) ∧
    (P.ext D V U).IsHartogsNumber (pairing m.zfc) (e κ) (e P.X) ∧
    (P.ext D V U).SatisfiesSentence continuumTwo := by
  obtain ⟨_,chain,w⟩ := P.unrestricted lt h
  have reg := P.regular_of_chain lt h gen m chain
  exact ⟨reg,P.second lt.2.1.isLimitOrdinal h gen m (P.first_lt lt) reg.1,
    w.all_generics (ZFC.models_zf_l P.z) gen⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

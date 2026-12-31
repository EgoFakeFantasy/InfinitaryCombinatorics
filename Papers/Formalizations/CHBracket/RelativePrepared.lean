import Formalizations.CHBracket.RelativeTransferCode
import Formalizations.CHBracket.RelativeWeakCardinal

/-!
# The full ground preparation in ZFC

On each fixed cardinal this adds inaccessibility and all the local
calculations to the countably closed source hypothesis. The resulting
statement is equivalent in ZFC to the original hypothesis.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

set_predicate PrepareAll_d / prepareAll_m () bound in S :=
  ⟪∀ k U D w, start_sat_l(k) → Formula.satisfies_isOmega_iff(w) →
    countableSource_sat_l(U,k,w) → measure_sat_l(k,U,D) → prepared_sat_l(k,U,D,w)⟫

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate Ready_d / ready_m (k) in S using I :=
  ⟪start_sat_l(k) ∧ inaccessible_sat_l(k) ∧
    ∃ w V, Formula.satisfies_isOmega_iff(w) ∧ v_sat_l(k,V) ∧
    ∀ x, light_sat_l(k,x) → ∃ U D,
      countableSource_sat_l(U,k,w) ∧ V ∈ U ∧ x ∈ U ∧ measure_sat_l(k,U,D) ∧
      prepared_sat_l(k,U,D,w)⟫

set_predicate ReadyIff_d / readyIff_m () bound in S using I :=
  ⟪∀ k, countableSupply_sat_l(k) ↔ ready_sat_l(k)⟫

set_predicate HasReady_d / hasReady_m () bound in S using I :=
  ⟪∃ k, ready_sat_l(k)⟫

end

def prepareAll : Sentence := ⟨prepareAll_m,prepareAll_m_freeClosed⟩
def readyIff : Sentence := ⟨readyIff_m,readyIff_m_freeClosed⟩
def hasReady : Sentence := ⟨hasReady_m,hasReady_m_freeClosed⟩

theorem prepare_all (z : S.Models ZFC) : PrepareAll_d (S := S) := by
  intro k U D w s o a d
  let W := loadFrame z s a d
  exact W.prepare o a.2.2.2.2

theorem derive_preparation : Derives ZFC prepareAll := by
  apply Object.LargeModels.complete (.zf .extensionality)
  intro M z
  rw [Object.at_env _ M.nonempty.some]
  exact (prepareAll_sat_l z.1 _).mpr (prepare_all z)

theorem ready_iff (z : S.Models ZFC) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
    CountableSupply_d I κ ↔ Ready_d I κ := by
  dsimp only
  constructor
  · intro h
    have p := (local_of_supply z h).inaccessible z
    obtain ⟨s,w,V,o,v,t⟩ := h
    refine ⟨s,p,w,V,o,v,fun x m => ?_⟩
    obtain ⟨U,D,a,b,c,d⟩ := t x m
    exact ⟨U,D,a,b,c,d,prepare_all z _ _ _ _ s o a d⟩
  rintro ⟨s,_,w,V,o,v,t⟩
  refine ⟨s,w,V,o,v,fun x m => ?_⟩
  obtain ⟨U,D,a,b,c,d,_⟩ := t x m
  exact ⟨U,D,a,b,c,d⟩

theorem derive_ready_iff : Derives ZFC readyIff := by
  apply Object.LargeModels.complete (.zf .extensionality)
  intro M z
  let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
  rw [Object.at_env _ M.nonempty.some]
  exact (readyIff_sat_l I z.1 _).mpr (fun _ => ready_iff z)

theorem ready_sentence (z : S.Models ZFC) : S.SatisfiesSentence hasSupply ↔
    S.SatisfiesSentence hasReady := by
  let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
  rw [Object.at_env _ S.nonempty.some,Object.at_env _ S.nonempty.some,
    hasSupply,hasReady,hasSupply_sat_l I z.1,hasReady_sat_l I z.1]
  exact exists_congr fun _ => ready_iff z

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

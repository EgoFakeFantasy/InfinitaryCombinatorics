import RandomComparison

/-! The random-test characterization in the object calculus. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomCode
open CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Coding_d / coding_m () bound in M using I :=
  ⟪∀ w P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    (∃ E, alphabet_sat_l(w,E)) ∧ (∃ J, partition_sat_l(w,J)) ∧
    ∀ E J, alphabet_sat_l(w,E) → partition_sat_l(w,J) →
      (∀ X, X ⊆ P → (null_sat_l(w,P,X) ↔ ∃ f,
        Formula.satisfies_isFunctionFromTo_iff(f,w,w) ∧ encodes_sat_l(w,E,J,X,f))) ∧
      ∃ F, ∀ χ H N, hsub_sat_l(w,χ,H,N) → w ∈ N → F ∈ N →
        (∀ x, random_sat_l(w,P,N,x) ↔ passes_sat_l(w,E,J,N,x)) ∧
        ∀ X, X ⊆ P → ¬ null_sat_l(w,P,X) → ∃ x ∈ X, passes_sat_l(w,E,J,N,x)⟫

noncomputable def coding : Sentence := ⟨coding_m,coding_m_freeClosed⟩

theoremₛ realizes_coding : Coding_d pairs := by
  intro w P hw py
  refine ⟨alphabet Z hw,partition Z hw,?_⟩
  intro E J alpha part
  obtain_dep ⟨F,control⟩ := random_iff Z hw py alpha part
  refine ⟨fun X sub => tests_iff Z hw py alpha part sub,F,?_⟩
  intro χ I N hull wn fn
  have law := control χ I N hull wn fn
  refine ⟨law,?_⟩
  intro X sub pos
  obtain_dep ⟨x,hx,rand⟩ := randoms Z hw py hull.2.2.2.2.1 pos sub
  exact ⟨x,hx,(law x).mp rand⟩

/-- Each individual positive set has a point passing all tests of
the hull. There is no requirement that the positive set belong to it. -/
theoremₛ derives_coding : Derives ZFC coding := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (coding_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (realizes_coding z)

end RandomCode
end InfinitaryCombinatorics.CountableSupport

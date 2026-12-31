import CategoryAdditivity
import CategoryCofinality
import StemDifference
import CategoryLaws

/-! The ZFC identities add(ℳ) = min{𝔟,cov(ℳ)} and cof(ℳ) = max{𝔡,non(ℳ)}. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

variable (M : Structure.{u}) in
set_predicate Equations_d / equations_m (a v n l b d) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(a,b) ∨ a ∈ b) ∧
    (Formula.satisfies_extensionalEq_iff_eq(a,v) ∨ a ∈ v) ∧
    (Formula.satisfies_extensionalEq_iff_eq(a,b) ∨ Formula.satisfies_extensionalEq_iff_eq(a,v)) ∧
    (Formula.satisfies_extensionalEq_iff_eq(d,l) ∨ d ∈ l) ∧
    (Formula.satisfies_extensionalEq_iff_eq(n,l) ∨ n ∈ l) ∧
    (Formula.satisfies_extensionalEq_iff_eq(d,l) ∨ Formula.satisfies_extensionalEq_iff_eq(n,l))⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Identities_d / identities_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) → ∃ S N a v n l b d,
    spectrum_sat_l(w,S,N,a,v,n,l) ∧ Values.unbLeast_sat_l(w,b) ∧
    Values.domLeast_sat_l(w,d) ∧ equations_sat_l(a,v,n,l,b,d)⟫

noncomputable def identities : Sentence := ⟨identities_m,identities_m_freeClosed⟩

theoremₛ equations (hw : M.IsOmega w) (spec : Spectrum_d pairs w S N a v n l)
    (bn : Values.UnbLeast_d pairs w b) (dn : Values.DomLeast_d pairs w d) :
    Equations_d M a v n l b d := by
  obtain ⟨space,ad,cv,non,cof⟩ := spec
  obtain ⟨ab,av,eq⟩ := add_eq_min Z hw space ad bn cv
  exact ⟨ab,av,eq,cof_eq_max Z hw space cof dn non⟩

/-- Both identities with all six minima in the conclusion. -/
theoremₛ derives_identities : Derives ZFC identities := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro Q z
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (identities_sat_l (pairing z) z.1 (⟨Fin.elim0,f⟩ : Env Q 0)).mpr
  intro w hw
  obtain_dep ⟨_,_,S,N,a,v,n,l,b,d,_,_,spec,bn,dn,_⟩ := realizes z w hw
  exact ⟨S,N,a,v,n,l,b,d,spec,bn,dn,equations z hw spec bn dn⟩

/-- If 𝔟 is the continuum, a covering calculation alone suffices to
compute the other three category characteristics. -/
theoremₛ at_high_b (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (py : M.IsPowerSetOf P w) (card : M.IsCardinalOf pairs c P)
    (bn : Values.UnbLeast_d pairs w c) (cv : Cov_d pairs w S N v) :
    Spectrum_d pairs w S N v v c c := by
  obtain_dep ⟨a,_,n,l,ad,_,non,cof⟩ := existence Z hw space py card
  have bound : (inclusion M w S N).Minimum pairs l := InternalRelation.minimum_iff.mpr cof
  have lc := bound.le Z card.1.1 (base_size Z hw space py card)
  have eqn : n = c := by
    rcases b_le_non Z hw space bn non with eq | cn
    · exact eq.symm
    exact (non.2.2 c cn N (size_bound Z hw py card space)
      ⟨fun _ h => h,proper Z hw space.1 space.2⟩).elim
  subst n
  have eql : l = c := by
    rcases lc with eq | lt
    · exact eq
    rcases non_le_cof Z hw space non cof with eq | gt
    · exact eq.symm
    exact (KP.mem_irrefl_d kp c (card.1.1.transitive l lt c gt)).elim
  subst l
  have eqa : a = v := by
    obtain ⟨_,av,eq⟩ := add_eq_min Z hw space ad bn cv
    rcases eq with eq | eq
    · subst a
      rcases av with eq | cv'
      · exact eq
      obtain_dep ⟨A,cap,cover⟩ := singletons Z hw space card.1.1 (size_bound Z hw py card space)
      exact (cv.2.2 c cv' A cap cover).elim
    exact eq
  subst a
  exact ⟨space,ad,cv,non,cof⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport

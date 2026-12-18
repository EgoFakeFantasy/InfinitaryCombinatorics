import CategoryExistence
import DominatingCofinality

/-! The ZFC category inequalities and existence of all six minima. -/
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Spectrum_d / spectrum_m (w S N a v n l) in M using I :=
  ⟪space_sat_l(w,S,N) ∧ add_sat_l(w,S,N,a) ∧ cov_sat_l(w,S,N,v) ∧
    non_sat_l(w,S,N,n) ∧ cof_sat_l(w,S,N,l)⟫

set_predicate Laws_d / laws_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) → ∃ P c S N a v n l b d,
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(c,P) ∧
    Spectrum_d(w,S,N,a,v,n,l) ∧ Values.unbLeast_sat_l(w,b) ∧ Values.domLeast_sat_l(w,d) ∧
    w ∈ a ∧
    (Formula.satisfies_extensionalEq_iff_eq(a,b) ∨ a ∈ b) ∧
    (Formula.satisfies_extensionalEq_iff_eq(a,v) ∨ a ∈ v) ∧
    (Formula.satisfies_extensionalEq_iff_eq(b,n) ∨ b ∈ n) ∧
    (Formula.satisfies_extensionalEq_iff_eq(v,d) ∨ v ∈ d) ∧
    (Formula.satisfies_extensionalEq_iff_eq(n,l) ∨ n ∈ l) ∧
    (Formula.satisfies_extensionalEq_iff_eq(d,l) ∨ d ∈ l) ∧
    (Formula.satisfies_extensionalEq_iff_eq(l,c) ∨ l ∈ c)⟫
end

noncomputable def laws : Sentence := ⟨laws_m,laws_m_freeClosed⟩

theoremₛ realizes : Laws_d pairs := by
  intro w hw
  obtainₛ P,py := ⟪𝒫(w)⟫
  obtain_dep ⟨c,card⟩ := ZFC.cardinal_rep_l pairs Z P
  obtain_dep ⟨S,N,space⟩ := universe_exists Z hw
  obtain_dep ⟨a,v,n,l,ha,hv,hn,hl⟩ := existence Z hw space py card
  obtain_dep ⟨b,d,_,hb,hd,_⟩ := Characteristics.bd_existence Z hw space.2
  have bound : (inclusion M w S N).Minimum pairs l := InternalRelation.minimum_iff.mpr hl
  exact ⟨P,c,S,N,a,v,n,l,b,d,py,card,⟨space,ha,hv,hn,hl⟩,hb,hd,
    add_large Z hw ha,add_le_b Z hw space ha hb,add_le_cov Z hw space ha hv,
    b_le_non Z hw space hb hn,cov_le_d Z hw space hv hd,
    non_le_cof Z hw space hn hl,d_le_cof Z hw space hd hl,
    bound.le Z card.1.1 (base_size Z hw space py card)⟩

theoremₛ derives_laws : Derives ZFC laws := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (laws_sat_l (pairing z) z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (realizes z)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport

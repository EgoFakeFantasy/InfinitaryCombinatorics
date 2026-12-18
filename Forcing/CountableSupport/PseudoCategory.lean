import MatchPseudo
import CategoryAdditivity
import DenseBounding

/-! The pseudointersection number bounds category additivity from below. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory.Pseudo
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
variable {o : M.Domain}

open Characteristics

/-- No cover by fewer than 𝔭 many meager sets. -/
theoremₛ p_le_cov (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (pn : PAt_d pairs w p) (cv : Cov_d pairs w S N c) : p = c ∨ M.mem p c := by
  rcases KP.ordinal_trichotomy_l kp pn.1.1 cv.1.1 with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  have upper : (membership M w S N).Upper pairs c := cv.2.1
  have inf : M.IsInfiniteCardinal pairs w c := by
    obtain_dep ⟨A,⟨f,hf⟩,bad⟩ := cv.2.1
    have no (cw : M.MemberSubset c w) : False := by
      obtain_dep ⟨g,hg⟩ := ZF.exists_inclusionInjection zf pairs cw
      exact small_bounded Z hw (ZF.exists_compositionInjection zf pairs hf hg)
        (cover_unbounded Z hw space bad)
    rcases KP.ordinal_trichotomy_l kp cv.1.1 (hw.isOrdinal kp) with same | cw | wc
    · subst c
      exact (no (fun _ h => h)).elim
    · exact (no ((hw.isOrdinal kp).transitive.memberSubset cw)).elim
    exact ⟨cv.1,ZF.exists_inclusionInjection zf pairs (cv.1.1.transitive.memberSubset wc)⟩
  exact (InternalRelation.below_iff.mp
    (below_cov_of_matches Z hw space cv.1.1 (below_p Z hw space.1 pn inf gt)) upper).elim

/-- The category identity combines the trial argument with 𝔭 ≤ 𝔥 ≤ 𝔟. -/
theoremₛ p_le_add (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (pn : PAt_d pairs w p) (ad : Add_d pairs w S N a) :
    p = a ∨ M.mem p a := by
  obtainₛ P,py := ⟪𝒫(w)⟫
  obtain_dep ⟨c,card⟩ := ZFC.cardinal_rep_l pairs Z P
  obtain_dep ⟨_,v,_,_,_,cv,_⟩ := BaireCategory.existence Z hw space py card
  obtain_dep ⟨b,_,_,bn,_⟩ := bd_existence Z hw space.2
  rcases (add_eq_min Z hw space ad bn cv).2.2 with eq | eq
  · subst b
    obtain_dep ⟨_,h,_,_,_,hn,_⟩ := Characteristics.existence Z hw py
    have le := p_le_h Z hw py pn hn
    rcases h_le_b Z hw py space.2 hn bn with same | ha
    · exact same ▸ le
    exact .inr (le.elim (fun e => e.symm ▸ ha) (ad.1.1.transitive h ha p))
  exact eq.symm ▸ p_le_cov Z hw space pn cv

theoremₛ p_of_small_cover (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (one : M.IsHartogsNumber pairs k w) (cv : Cov_d pairs w S N k) :
    PAt_d pairs w k := by
  obtainₛ P,py := ⟪𝒫(w)⟫
  obtain_dep ⟨p,_,_,_,pn,_⟩ := Characteristics.existence Z hw py
  rcases p_le_cov Z hw space pn cv with eq | lt
  · exact eq ▸ pn
  obtain_dep ⟨A,⟨f,hf⟩,bad⟩ := pn.2.1
  obtain_dep ⟨g,hg⟩ := (one.2 p pn.1.1).mp lt
  exact ((small_families Z hw py (ZF.exists_compositionInjection zf pairs hf hg)).1 bad).elim

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Laws_d / laws_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) → ∃ p S N a v, pAt_sat_l(w,p) ∧
    space_sat_l(w,S,N) ∧ add_sat_l(w,S,N,a) ∧ cov_sat_l(w,S,N,v) ∧
    (Formula.satisfies_extensionalEq_iff_eq(p,a) ∨ p ∈ a) ∧
    (Formula.satisfies_extensionalEq_iff_eq(p,v) ∨ p ∈ v) ∧
    ∀ κ ∈ p, Formula.satisfies_isInfiniteCardinal_iff(w,κ) → matchesAt_sat_l(w,κ)⟫

noncomputable def laws : Sentence := ⟨laws_m,laws_m_freeClosed⟩

theoremₛ derives_laws : Derives ZFC laws := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro M z
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (laws_sat_l (pairing z) z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro w hw
  obtainₛ P,py := ⟪𝒫(w)⟫
  obtain_dep ⟨p,_,_,_,pn,_⟩ := Characteristics.existence z hw py
  obtain_dep ⟨c,card⟩ := ZFC.cardinal_rep_l (pairing z) z P
  obtain_dep ⟨S,N,space⟩ := universe_exists z hw
  obtain_dep ⟨a,v,_,_,ad,cv,_⟩ := BaireCategory.existence z hw space py card
  exact ⟨p,S,N,a,v,pn,space,ad,cv,p_le_add z hw space pn ad,p_le_cov z hw space pn cv,
    fun _ lt inf => below_p z hw space.1 pn inf lt⟩

end BaireCategory.Pseudo

end InfinitaryCombinatorics.CountableSupport

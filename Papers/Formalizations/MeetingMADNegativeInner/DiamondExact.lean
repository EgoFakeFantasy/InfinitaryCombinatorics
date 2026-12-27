import Formalizations.MeetingMADNegativeInner.DiamondDecode
import ReflectRow

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal InfinitaryCombinatorics.CountableSupport

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- A slot at a literal earlier row determines a unique actual condition. -/
theorem occSlot_functional {δ F H b w β ξ p q : M.Domain}
    (sys : Row_system_d I δ F H b)
    (hp : OccSlot_d I w F H β ξ p) (hq : OccSlot_d I w F H β ξ q) :
    p = q := by
  obtain ⟨B,R,f,hB,hR,hf,hξ,hp'⟩ := hp
  obtain ⟨B',R',f',hB',hR',hf',_,hq'⟩ := hq
  have eqB := sys.conditions.2.1.2 β B B' hB hB'
  have eqR := sys.relations.2.1.2 β R R' hR hR'
  subst B' R'
  have eq := canonDense_unique C hf hf'
  subst f'
  exact hf.1.1.1.2 ξ p q hp' hq'

/-- Earlier dictionary conditions really are members of the current prefix
forcing by the actual row-system link. -/
theorem occSlot_in_prefix {δ F H b w β ξ p α B R : M.Domain}
    (sys : Row_system_d I δ F H b) (oa : M.IsOrdinal α) (hβ : M.mem β α)
    (hB : Entry_d M α B F) (hR : Entry_d M α R H)
    (occ : OccSlot_d I w F H β ξ p) : M.mem p B := by
  obtain ⟨D,V,f,hd,hv,hf,_,hp⟩ := occ
  exact (sys.links β α D V B R hd hv hB hR (oa.transitive.memberSubset hβ)).mem p
    (hf.1.1.output_mem_of_pairMember hp)

/-- Exact entry recovery at a correctly guessed cut of the actual countable-
support row history. Code includes every earlier dictionary occurrence; the
coefficient closure theorem is the only required localization condition. -/
theorem diamond_prefix_name_exact
    {om w γ δ F H F' H' b B R A P g T guess r : M.Domain}
    (reg : M.IsRegularCardinal I γ) (aγ : M.mem A γ)
    (wa : M.mem w A) (oma : M.mem om A)
    (sys : Row_system_d I δ F H b)
    (hb : Entry_d M A B F) (hr : Entry_d M A R H)
    (prod : M.IsCartesianProduct I P γ γ)
    (fn : M.IsSetInjectionFromTo I g P γ)
    (cut : ∀ x y z, PairCode_d I g x y z → (M.mem z A ↔ M.mem x A ∧ M.mem y A))
    (cutF : ∀ i, M.mem i A → ∀ C, Entry_d M i C F' ↔ Entry_d M i C F)
    (cutH : ∀ i, M.mem i A → ∀ S, Entry_d M i S H' ↔ Entry_d M i S H)
    (code : ∀ t, M.mem t T ↔ M.mem t γ ∧ CodePoint_d I g w om γ F H b r t)
    (trace : ∀ t, M.mem t guess ↔ M.mem t T ∧ M.mem t A)
    (close : ∀ i, M.mem i A → ∀ n, M.mem n om → ∀ z, KPair_d M z i n →
      ∀ s p, Check_d M b z s → Entry_d M s p r →
        ∃ β, M.mem β A ∧ occurrenceSchema.denote (occurrenceEnv w F H) p β) :
    ∃ W rA, M.IsCartesianProduct I W A om ∧ Name_d M B rA ∧
      (∀ s p, Entry_d M s p rA ↔ M.mem p B ∧ DecodeEdge_d I g w om A F' H' b guess s p) ∧
      (∀ s p, Entry_d M s p rA → ∃ z, M.mem z W ∧ Check_d M b z s) ∧
      ∀ i, M.mem i A → ∀ n, M.mem n om → ∀ z, KPair_d M z i n →
        ∀ s p, Check_d M b z s → (Entry_d M s p rA ↔ Entry_d M s p r) := by
  let ao := reg.isCardinal.1.mem aγ
  obtain ⟨W,hW⟩ := ZF.exists_cartesianProduct Z I A om
  obtain ⟨rA,nr,gr,supp⟩ := decoded_name C (sys.stages A B R hb hr).base hW
  refine ⟨W,rA,hW,nr,gr,supp,fun i hi n hn z pair s p cs => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨_,i',hi',n',hn',β,hβ,ξ,hξ,t,ht,word,z',pair',cs',occ⟩ := (gr s p).mp e
    have zeq := check_injective_l M Z.1 (check_ind_l M Z) (KP.exists_pair K) b z z' s cs cs'
    subst z'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    obtain ⟨_,intarget⟩ := (code t).mp ((trace t).mp ht).1
    obtain ⟨j,hj,k,hk,β',hβ',ξ',hξ',word',z',s',p',pair',cs',rp',occ'⟩ := intarget
    obtain ⟨rfl,rfl,rfl,rfl⟩ := wordCode_injective C fn word word'
    have zsame := kpair_unique_l M Z.1 pair pair'
    subst z'
    have ssame := check_unique_l M Z.1 (check_ind_l M Z) b z s s' cs cs'
    subst s'
    have occglobal := (occSlot_history_iff C hβ cutF cutH).mp occ
    have peq := occSlot_functional C sys occglobal occ'
    exact peq.symm ▸ rp'
  · intro ep
    obtain ⟨β,hβ,occ⟩ := close i hi n hn z pair s p cs ep
    obtain ⟨ξ,hξ,slot⟩ := (occurrenceSchema_read C w F H p β).mp occ
    have nA := ao.transitive om oma n hn
    have ξA := ao.transitive w wa ξ hξ
    have trans := reg.isCardinal.1.transitive A aγ
    obtain ⟨t,tγ,word⟩ := wordCode_total C prod fn (trans i hi) (trans n nA)
      (trans β hβ) (trans ξ ξA)
    have tA := (wordCode_at_cut C cut word).mpr ⟨hi,nA,hβ,ξA⟩
    have tT := (code t).mpr ⟨tγ,i,trans i hi,n,hn,β,trans β hβ,ξ,hξ,word,z,s,p,pair,cs,ep,slot⟩
    have tG := (trace t).mpr ⟨tT,tA⟩
    have slot' := (occSlot_history_iff C hβ cutF cutH).mpr slot
    have pB := occSlot_in_prefix C sys ao hβ hb hr slot
    exact (gr s p).mpr ⟨pB,i,hi,n,hn,β,hβ,ξ,hξ,t,tG,word,z,pair,cs,slot'⟩

#print axioms diamond_prefix_name_exact

end

end Formalizations.MeetingMADNegativeInner


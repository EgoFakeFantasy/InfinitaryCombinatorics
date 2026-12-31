import CategorySplice
import CategoryMinima

/-! A comeager set of parameters works after each finite change. -/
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
variable (M : Structure.{u})

set_predicate Reaches_d / reaches_m (S R s p i) in M :=
  ⟪∃ t ∈ S, entry_sat_l(i,t,R) ∧ s ⊆ t ∧ ∀ v ∈ t, v ∈ s ∨ v ∈ p⟫

set_predicate Ready_d / ready_m (w S R p) in M :=
  ⟪∀ s ∈ S, ∀ i ∈ w, Reaches_d(S,R,s,p,i)⟫
end

/-- Replacing the prefix of the parameter by s leaves enough freedom
to enter any prescribed dense row. -/
theoremₛ reach (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (dense : DenseRows_d M w S R) (hs : M.mem s S) (hi : M.mem i w)
    (hu : M.mem u S) :
    ∃ r, M.mem r S ∧ M.MemberSubset u r ∧ Reaches_d M S R s r i := by
  obtain_dep ⟨p,hp,write⟩ := splice Z hw space hs hu
  obtain_dep ⟨t,ht,pt,it⟩ := dense i hi p hp
  obtain_dep ⟨r,hr,back⟩ := splice Z hw space hu ht
  obtain_dep ⟨_,_,ft⟩ := (space t).mp ht
  exact ⟨r,hr,back.1,t,ht,it,fun v hv => pt v (write.1 v hv),restore Z ft write pt back⟩

/-- The bad parameters are meager. The set of exceptional parameters
depends only on the original dense-open code. -/
theoremₛ ready_except (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (dense : DenseRows_d M w S R) :
    ∃ Y, Member_d M w S N Y ∧ ∀ p, M.mem p N → ¬ M.mem p Y → Ready_d M w S R p := by
  obtainₛ Y,mem := ⟪p ∈ N | ¬ ready_sat_l(w,S,R,p)⟫
  refine ⟨Y,⟨fun p hp => ((mem p).mp hp).1,?_⟩,
    fun p hp out => Classical.byContradiction fun bad => out ((mem p).mpr ⟨hp,bad⟩)⟩
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨L,words,small⟩ := ZF.fseq_countable_space_l pairs zf hw refl
  have eq := unique_space Z space.1 words
  subst L
  obtainₛ P,prod := ⟪S × w⟫ using pairs
  obtain_dep ⟨E,inj⟩ := ZF.countable_product_l pairs zf hw small refl prod
  obtainₛ W,square := ⟪w × S⟫ using pairs
  obtainₛ D,test := ⟪v ∈ W | ∃ k r, kpair_sat_l(v,k,r) ∧
    ∀ a s i, entry_sat_l(a,k,E) → kpair_sat_l(a,s,i) → reaches_sat_l(S,R,s,r,i)⟫
  refine ⟨D,?_,?_⟩
  · intro k hk u hu
    have row r (hr : M.mem r S) (ur : M.MemberSubset u r)
        (law : ∀ a s i, Entry_d M a k E → KPair_d M a s i → Reaches_d M S R s r i) :
        ∃ t, M.mem t S ∧ M.MemberSubset u t ∧ Entry_d M k t D := by
      obtain_dep ⟨v,vr⟩ := (pairs).total k r
      exact ⟨r,hr,ur,v,vr,(test v).mpr ⟨(square v).mpr ⟨k,hk,r,hr,vr⟩,k,r,vr,law⟩⟩
    by_cases used : ∃ a, Entry_d M a k E
    · obtain_dep ⟨a,ak⟩ := used
      obtain_dep ⟨s,hs,i,hi,si⟩ := (prod a).mp (inj.1.input_mem_of_pairMember ak)
      obtain_dep ⟨r,hr,ur,good⟩ := reach Z hw space.1 dense hs hi hu
      apply row r hr ur
      intro b t j bk tj
      have eq := inj.2 a b k ak bk
      subst b
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M si tj
      exact good
    exact row u hu (fun _ h => h) (fun a _ _ ak _ => (used ⟨a,ak⟩).elim)
  intro p hp all
  apply ((mem p).mp hp).2
  intro s hs i hi
  obtain_dep ⟨a,si⟩ := (pairs).total s i
  obtain_dep ⟨k,hk,ak⟩ := inj.1.2.2 a ((prod a).mpr ⟨s,hs,i,hi,si⟩)
  obtain_dep ⟨r,_,⟨v,vr,hv⟩,rp⟩ := all k hk
  obtain_dep ⟨_,j,u,vu,law⟩ := (test v).mp hv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vr vu
  obtain_dep ⟨t,ht,it,st,cover⟩ := law a s i ak si
  exact ⟨t,ht,it,st,fun v hv => (cover v hv).imp_right (rp v)⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport

import LaverFiniteCover
import StemAgreement
import SlalomSize

/-! Finite lists for a slow Laver fusion, starting with a single trunk. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

/-- A list of conditions can overlap. An index records a persistent
trunk, while the condition at that index is refined at later stages. -/
set_predicate Slot_d / slot_m (ω L j t) in M using I :=
  ⟪∃ p, entry_sat_l(j,p,L) ∧ trunk_sat_l(ω,p,t)⟫

set_predicate Live_d / live_m (ω L t) in M using I :=
  ⟪∃ j, Slot_d(ω,L,j,t)⟫

set_predicate Batch_d / batch_m (ω S A T H F z i L) in M using I :=
  ⟪∃ k d, Formula.satisfies_isSuccessor_iff(k,i) ∧ entry_sat_l(i,d,F) ∧
    Formula.satisfies_isFunctionFromTo_iff(L,k,A) ∧
    (∀ j p, entry_sat_l(j,p,L) → Narrow.reads_sat_l(A,T,H,d,p)) ∧
    ∀ t, Live_d(ω,L,t) → t ∈ S ∧ z ⊆ t ∧
      ∀ x ∈ S, z ⊆ x → x ⊆ t → Live_d(ω,L,x)⟫

set_predicate Refines_d / refines_m (ω L K) in M using I :=
  ⟪(∀ j t, Slot_d(ω,L,j,t) → Slot_d(ω,K,j,t)) ∧
    ∀ j q, entry_sat_l(j,q,K) → ∃ i p, entry_sat_l(i,p,L) ∧ q ⊆ p⟫

set_predicate Visits_d / visits_m (ω J i L K) in M using I :=
  ⟪Refines_d(ω,L,K) ∧ ∀ j t, entry_sat_l(i,j,J) → Slot_d(ω,L,j,t) →
    ∃ b ∈ ω, i ∈ b ∧ ∃ v, fseq_end_sat_l(ω,v,t,b) ∧ Live_d(ω,K,v)⟫
end

theoremₛ unique_trunk (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hp : M.mem p A) (a : Trunk_d pairs ω p t) (b : Trunk_d pairs ω p v) : t = v := by
  have tv := stem_le Z hw pos m hp a (b.2.2 v b.1 (fun _ h => h))
  have vt := stem_le Z hw pos m hp b (a.2.2 t a.1 (fun _ h => h))
  exact Z.1.eq_of_same_members t v (fun x => ⟨tv x,vt x⟩)

/-- At stage zero only the original trunk is live. -/
theoremₛ initial_batch (hw : M.IsOmega ω) (pos : order) (m : aux)
    (tab : Bounding.Table M ω A T H) (valid : Narrow.Valid M a H)
    (fa : Narrow.Positive_d pairs ω a) (hp : M.mem p A) (tr : Trunk_d pairs ω p z)
    (ho : M.mem o ω) (fn : M.IsSetFunctionFromTo pairs F ω ω) :
    ∃ L, Batch_d pairs ω S A T H F z o L ∧ ∀ j r, Entry_d M j r L → M.MemberSubset r p := by
  obtain_dep ⟨k,sk,_⟩ := hw.1.2 o ho
  obtain_dep ⟨d,hd,od⟩ := fn.2.2 o ho
  obtain_dep ⟨q,hq,tq,sub,read⟩ := read_block Z hw pos m tab valid fa hp tr hd
  obtain_dep ⟨L,fl,law⟩ := ZF.exists_constantFunction zf pairs (source := k) hq
  refine ⟨L,⟨k,d,sk,od,fl,fun j r jr => ((law j r).mp jr).2.symm ▸ read,?_⟩,
    fun j r jr => ((law j r).mp jr).2.symm ▸ sub⟩
  rintro t ⟨j,r,jr,trunk⟩
  have eq := ((law j r).mp jr).2
  subst r
  have same := unique_trunk Z hw pos m hq trunk tq
  subst t
  refine ⟨(trees Z pos hq).2.1.1 z tq.1,fun _ e => e,?_⟩
  intro x _ zx xz
  have eq := Z.1.eq_of_same_members x z (fun y => ⟨xz y,zx y⟩)
  exact ⟨o,q,(law o q).mpr ⟨sk.predecessor_mem,rfl⟩,eq.symm ▸ tq⟩

end Laver
end InfinitaryCombinatorics.CountableSupport

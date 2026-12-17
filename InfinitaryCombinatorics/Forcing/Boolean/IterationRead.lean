import InfinitaryCombinatorics.Forcing.Boolean.Minima
import ReapingSentence

/-! Compare the two internal descriptions of the same four invariants.
The iteration files use strict tails and entries of arbitrary range.
The Boolean readers use inclusive tails and bounded graph tests. All
changes of cutoff take place in the model's omega. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {w : M.Domain}
  (hw : M.IsOmega w) {x s f g X : M.Domain}
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => pairing Z
include Z hw

private theorem strict {i j} (_hi : M.mem i w) (hj : M.mem j w)
    (lt : M.mem i j) : ¬ M.mem j i := by
  intro h
  exact KP.mem_irrefl_d kp j (((hw.isOrdinal kp).mem hj).transitive i lt j h)

private theorem later {k n i} (sk : M.SuccessorOf k n) (hn : M.mem n w)
    (hi : M.mem i w) (ge : ¬ M.mem i k) : M.mem n i := by
  rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi n hn with e | h | h
  · exact (ge ((sk i).mpr (.inr e))).elim
  · exact (ge ((sk i).mpr (.inl h))).elim
  exact h

theoremₛ cofinal_iff (R : M.Domain → Prop) :
    (∀ k, M.mem k w → ∃ n, M.mem n w ∧ ¬ M.mem n k ∧ R n) ↔
    (∀ k, M.mem k w → ∃ n, M.mem n w ∧ M.mem k n ∧ R n) := by
  constructor
  · intro h k hk
    obtain_dep ⟨a,sa,ha⟩ := hw.1.2 k hk
    obtain_dep ⟨n,hn,ge,r⟩ := h a ha
    exact ⟨n,hn,later Z hw sa hk hn ge,r⟩
  intro h k hk
  obtain_dep ⟨n,hn,lt,r⟩ := h k hk
  exact ⟨n,hn,strict Z hw hk hn lt,r⟩

theoremₛ large_iff (sub : M.MemberSubset x w) :
    Large_d M w x ↔ ∀ k, M.mem k w → ∃ n, M.mem n x ∧ M.mem k n := by
  rw [show Large_d M w x ↔ _ from cofinal_iff Z hw (fun n => M.mem n x)]
  exact ⟨fun h k hk => let ⟨n,_,lt,hx⟩ := h k hk; ⟨n,hx,lt⟩,
    fun h k hk => let ⟨n,hx,lt⟩ := h k hk; ⟨n,sub n hx,lt,hx⟩⟩

theoremₛ cuts_iff (sub : M.MemberSubset x w) :
    Cuts_d M w x s ↔ Split_d M w x s := by
  unfold Cuts_d
  rw [cofinal_iff Z hw (fun n => M.mem n x ∧ M.mem n s),
    cofinal_iff Z hw (fun n => M.mem n x ∧ ¬ M.mem n s)]
  constructor
  · rintro ⟨a,b⟩ k hk
    obtain_dep ⟨i,_,ki,ix,si⟩ := a k hk
    obtain_dep ⟨j,_,kj,jx,sj⟩ := b k hk
    exact ⟨⟨i,ix,ki,si⟩,j,jx,kj,sj⟩
  intro h
  constructor
  · intro k hk
    obtain_dep ⟨i,ix,ki,si⟩ := (h k hk).1
    exact ⟨i,sub i ix,ki,ix,si⟩
  intro k hk
  obtain_dep ⟨j,jx,kj,sj⟩ := (h k hk).2
  exact ⟨j,sub j jx,kj,jx,sj⟩

theoremₛ leStar_iff (hf : M.IsSetFunctionFromTo pairs f w w)
    (hg : M.IsSetFunctionFromTo pairs g w w) :
    LeStar_d pairs w f g ↔ LeStar M w f g := by
  constructor
  · rintro ⟨k,hk,h⟩
    refine ⟨k,hk,?_⟩
    intro i hi ki a b fa gb
    have ha := hf.output_mem_of_pairMember fa
    have hb := hg.output_mem_of_pairMember gb
    rcases (hw.isOrdinal kp).wellOrder.linear.compare a ha b hb with e | ab | ba
    · exact .inl (Z.1.eq_of_same_members a b e)
    · exact .inr ab
    exact (h i hi (strict Z hw hk hi ki) a ha b hb ba ⟨fa,gb⟩).elim
  rintro ⟨n,hn,h⟩
  obtain_dep ⟨k,sk,hk⟩ := hw.1.2 n hn
  refine ⟨k,hk,?_⟩
  rintro i hi ge a ha b hb ba ⟨fa,gb⟩
  rcases h i hi (later Z hw sk hn hi ge) a b fa gb with e | ab
  · exact KP.mem_irrefl_d kp b (e ▸ ba)
  exact strict Z hw hb ha ba ab

end Iteration
end InfinitaryCombinatorics.Forcing.Boolean

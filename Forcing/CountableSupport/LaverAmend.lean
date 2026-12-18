import LaverLists

/-! Amending finite lists of reading conditions while retaining all old trunks. -/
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

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Amend_d / amend_m (ω A T H L d k s j q) in M using I :=
  ⟪Narrow.reads_sat_l(A,T,H,d,q) ∧
    (Formula.satisfies_extensionalEq_iff_eq(j,k) → Formula.satisfies_extensionalEq_iff_eq(q,s)) ∧
    ∀ p, entry_sat_l(j,p,L) → q ⊆ p ∧ ∀ t, trunk_sat_l(ω,p,t) → trunk_sat_l(ω,q,t)⟫

/-- Refine each existing condition purely for the next block, and
insert a new one at the last index. -/
theoremₛ amend (hw : M.IsOmega ω) (pos : order) (m : aux)
    (tab : Bounding.Table M ω A T H) (valid : Narrow.Valid M a H)
    (fa : Narrow.Positive_d pairs ω a) (hd : M.mem d ω) (sl : M.SuccessorOf l k)
    (fl : M.IsSetFunctionFromTo pairs L k A) (hs : M.mem s A)
    (answer : Narrow.Reads_d M A T H d s) (added : ∃ j p, Entry_d M j p L ∧ M.MemberSubset s p) :
    ∃ K, M.IsSetFunctionFromTo pairs K l A ∧
      (∀ j q, Entry_d M j q K → Narrow.Reads_d M A T H d q) ∧ Entry_d M k s K ∧
      Refines_d pairs ω L K ∧ ∀ x, Live_d pairs ω K x → Live_d pairs ω L x ∨ Trunk_d pairs ω s x := by
  let ρ := ((((((((Definable.nilEnv ω).push ω).push A).push T).push H).push L).push d).push k).push s
  let φ : BinarySchema 8 := {
    code := closedₛ amend_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j q : φ.denote ρ j q ↔ Amend_d pairs ω A T H L d k s j q :=
    readₛ amend_sat_l pairs Z.1 ((ρ.push j).push q)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨K,fk,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := l) (Y := A) (by
    intro j hj
    rcases (sl j).mp hj with lt | eq
    · obtain_dep ⟨p,hp,jp⟩ := fl.2.2 j lt
      obtain_dep ⟨_,_,t,tr⟩ := trees Z pos hp
      obtain_dep ⟨q,hq,tq,qp,yes⟩ := read_block Z hw pos m tab valid fa hp tr hd
      refine ⟨q,hq,(rel j q).mpr ⟨yes,fun e => (KP.mem_irrefl_d kp k (e ▸ lt)).elim,?_⟩⟩
      intro u ju
      have eq := fl.1.2 j u p ju jp
      subst u
      exact ⟨qp,fun x tx => unique_trunk Z hw pos m hp tr tx ▸ tq⟩
    have eq' := Z.1.eq_of_same_members j k eq
    subst j
    exact ⟨s,hs,(rel k s).mpr ⟨answer,fun _ => rfl,fun _ kp' =>
      (KP.mem_irrefl_d kp k (fl.input_mem_of_pairMember kp')).elim⟩⟩)
  have info j q jq := (rel j q).mp (law j q jq)
  obtain_dep ⟨r,_,kr⟩ := fk.2.2 k sl.predecessor_mem
  have ks : Entry_d M k s K := (info k r kr).2.1 rfl ▸ kr
  refine ⟨K,fk,fun j q jq => (info j q jq).1,ks,⟨?_,?_⟩,?_⟩
  · rintro j t ⟨p,jp,tr⟩
    obtain_dep ⟨q,_,jq⟩ := fk.2.2 j ((sl j).mpr (.inl (fl.input_mem_of_pairMember jp)))
    exact ⟨q,jq,((info j q jq).2.2 p jp).2 t tr⟩
  · intro j q jq
    rcases (sl j).mp (fk.input_mem_of_pairMember jq) with lt | eq
    · obtain_dep ⟨p,_,jp⟩ := fl.2.2 j lt
      exact ⟨j,p,jp,((info j q jq).2.2 p jp).1⟩
    exact ((info j q jq).2.1 (Z.1.eq_of_same_members j k eq)).symm ▸ added
  rintro x ⟨j,q,jq,tx⟩
  rcases (sl j).mp (fk.input_mem_of_pairMember jq) with lt | eq
  · obtain_dep ⟨p,hp,jp⟩ := fl.2.2 j lt
    obtain_dep ⟨_,_,t,tr⟩ := trees Z pos hp
    have same := unique_trunk Z hw pos m (fk.output_mem_of_pairMember jq)
      (((info j q jq).2.2 p jp).2 t tr) tx
    exact .inl ⟨j,p,jp,same ▸ tr⟩
  exact .inr ((info j q jq).2.1 (Z.1.eq_of_same_members j k eq) ▸ tx)

end Laver
end InfinitaryCombinatorics.CountableSupport

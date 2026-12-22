import Formalizations.UniversalNull.PrefixSwaps

/-! The fixed algebra with no random coordinates has exactly two elements. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support

theoremₛ endpoints (reg : Regular_d M D V A S z)
    (alg : BooleanZF.Cba_d pairs A S z) (act : Acts_d pairs w P D V A S F G r)
    (action : Action_d pairs A S G U) (hx : x = z ∨ x = D) : M.mem x U := by
  have full : M.mem D A := by
    refine (reg.1 D).mpr ⟨fun p hp => ⟨hp,fun e => KP.mem_irrefl_d kp D (e ▸ hp)⟩,
      fun _ _ _ pq _ => pq.1,fun _ hp _ _ => hp⟩
  have xa : M.mem x A := hx.elim (fun h => h.symm ▸ alg.bot_mem) (fun h => h.symm ▸ full)
  refine (action.2.2.2.2 x).mpr ⟨xa,?_⟩
  intro h hh
  obtain_dep ⟨f,fh⟩ := (act.2.1 h).mp hh
  obtain_dep ⟨_,g,aut,_,lift⟩ := (act.2.2 f h).mp fh
  apply write_motion Z aut lift reg xa xa
  intro c d cd
  rcases hx with rfl|rfl
  · exact iff_of_false (reg.2.1 c) (reg.2.1 d)
  obtain ⟨hc,hd⟩ := aut.domain c d cd
  exact iff_of_true hc hd

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate EmptyInput_d / emptyInput_m () bound in M using K₀ :=
  ⟪∀ w P T R b, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(T,R,T) → b ∈ T → (∀ x ∈ T, entry_sat_l(x,b,R)) →
    ∃ X D V A S z F G r U, system_sat_l(w,P,X,T,R,b,D,V) ∧ cond_order_sat_l(D,V,D) ∧
      (∃ t ∈ D, ∀ p ∈ D, entry_sat_l(p,t,V)) ∧
      regular_sat_l(D,V,A,S,z) ∧ BooleanZF.cba_sat_l(A,S,z) ∧
      family_sat_l(w,P,X,F) ∧ acts_sat_l(w,P,D,V,A,S,F,G,r) ∧
      action_sat_l(A,S,G,U) ∧ Formula.satisfies_cardinalLessOrEqual_iff(F,w) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧
      ¬ Formula.satisfies_extensionalEq_iff_eq(z,D) ∧
      ∀ x, x ∈ U ↔ Formula.satisfies_extensionalEq_iff_eq(x,z) ∨ Formula.satisfies_extensionalEq_iff_eq(x,D)⟫

theoremₛ emptyInput_in_model : EmptyInput_d pairs := by
  intro w P T R b hw power labels hb top
  obtain_dep ⟨X,D,V,A,S,z,sys,ord,⟨t,ht,high⟩,reg,alg,_,_,fixed⟩ :=
    completion_in_model Z w P T R b hw power labels hb top
  obtain_dep ⟨F,fam⟩ := family_exists Z w P X
  obtain_dep ⟨G,r,act,gf⟩ := acts_exists Z hw power sys ord reg fam
  obtain_dep ⟨U,action⟩ := group_action Z hw power sys reg fam act
  have small := count_maps Z hw sys.1 (F := F) (fun f => (fam f).mp)
  refine ⟨X,D,V,A,S,z,F,G,r,U,sys,ord,⟨t,ht,high⟩,reg,alg,fam,act,action,small,
    CantorMass.trans Z gf small,fun eq => reg.2.1 t (eq.symm ▸ ht),fun x =>
    ⟨?_,endpoints Z reg alg act action⟩⟩
  intro hx
  obtain ⟨xa,inv⟩ := (action.2.2.2.2 x).mp hx
  exact fixed x xa fun _ h motion => inv h (swap_in_group Z hw power sys fam act motion)

def emptyInput : Sentence := ⟨emptyInput_m,emptyInput_m_freeClosed⟩

theoremₛ derives_emptyInput : Derives ZFC emptyInput := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (emptyInput_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (emptyInput_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix

import DefinableFactor
import YesMetaZFC.SetTheory.Card.FiniteFiber
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Card.Arithmetic.Equinumerosity

/-! Comparisons by internal injections for counting finite sets of bit patterns. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w

theoremₛ refl (A : M.Domain) : card A A :=
  ZF.exists_inclusionInjection zf pairs (fun _ h => h)

theoremₛ trans (ab : card A B) (bc : card B C) : card A C := by
  obtain_dep ⟨f,hf⟩ := ab
  obtain_dep ⟨g,hg⟩ := bc
  exact ZF.exists_compositionInjection zf pairs hf hg

theoremₛ inc (ab : M.MemberSubset A B) : card A B := ZF.exists_inclusionInjection zf pairs ab

theoremₛ total (A B : M.Domain) : card A B ∨ card B A := by
  obtain_dep ⟨k,hk,f,hf⟩ := ZFC.cardinal_rep_l pairs Z A
  obtain_dep ⟨l,hl,g,hg⟩ := ZFC.cardinal_rep_l pairs Z B
  have a : M.Equinumerous pairs k A := ⟨f,hf⟩
  have b : M.Equinumerous pairs l B := ⟨g,hg⟩
  obtain_dep ⟨u,hu⟩ := a.symm zf pairs
  obtain_dep ⟨v,hv⟩ := b.symm zf pairs
  rcases KP.ordinal_trichotomy_l kp hk.1 hl.1 with eq | lt | gt
  · subst l
    exact .inl (trans Z ⟨u,hu.1⟩ ⟨g,hg.1⟩)
  · exact .inl (trans Z ⟨u,hu.1⟩ (trans Z (inc Z (hl.1.transitive.memberSubset lt)) ⟨g,hg.1⟩))
  exact .inr (trans Z ⟨v,hv.1⟩ (trans Z (inc Z (hk.1.transitive.memberSubset gt)) ⟨f,hf.1⟩))

theoremₛ product (a : prod X A B) (b : prod Y C D) (ac : card A C) (bd : card B D) :
    card X Y := by
  obtain_dep ⟨f,hf⟩ := ac
  obtain_dep ⟨g,hg⟩ := bd
  exact ZF.exists_cartesianProductInjection zf pairs a b hf hg

theoremₛ swap (a : prod X A B) (b : prod Y B A) : card X Y := by
  obtain_dep ⟨_,f⟩ := ZF.exists_identityBijection zf pairs A
  obtain_dep ⟨_,g⟩ := ZF.exists_identityBijection zf pairs B
  obtain_dep ⟨h,e⟩ := ZF.equinumerous_swappedCartesianProduct zf pairs a b f g
  exact ⟨h,e.1⟩

theoremₛ assoc (ab : prod I A B) (abc : prod X I C) (bc : prod J B C) (ab' : prod Y A J) :
    card X Y := by
  obtain_dep ⟨h,e⟩ := ZF.equinumerous_associatedCartesianProduct zf pairs ab abc bc ab'
  exact ⟨h,e.1⟩

theoremₛ unassoc (ab : prod I A B) (abc : prod X I C) (bc : prod J B C) (ab' : prod Y A J) :
    card Y X := by
  obtain_dep ⟨h,e⟩ :=
    (ZF.equinumerous_associatedCartesianProduct zf pairs ab abc bc ab').symm zf pairs
  exact ⟨h,e.1⟩

theoremₛ finite_size (hw : M.IsOmega w) (fa : fin A) :
    ∃ k, M.mem k w ∧ M.Equinumerous pairs k A := by
  obtain_dep ⟨n,hn,sub⟩ := fa
  obtain_dep ⟨k,hk,f,hf⟩ := ZFC.cardinal_rep_l pairs Z A
  refine ⟨k,?_,f,hf⟩
  rcases KP.ordinal_trichotomy_l kp hk.1 ((hw.isOrdinal kp).mem hn) with eq | lt | gt
  · exact eq ▸ hn
  · exact (hw.isOrdinal kp).transitive n hn k lt
  exact (hk.2 n gt (ZF.equinumerous_of_cardinalLessOrEqual zf pairs
    (inc Z (hk.1.transitive.memberSubset gt)) (trans Z ⟨f,hf.1⟩ sub))).elim

/-- An injection from an internally finite set to a subset
forces equality. In particular this covers nonstandard finite sizes. -/
theoremₛ exhaust (hw : M.IsOmega w) (fa : fin A)
    (sub : M.MemberSubset B A) (le : card A B) : M.MemberSubset A B := by
  intro a ha
  apply Classical.byContradiction
  intro miss
  obtain_dep ⟨k,hk,eq⟩ := finite_size Z hw fa
  obtain_dep ⟨f,hf⟩ := eq.symm zf pairs
  obtain_dep ⟨t,ht,_⟩ := hf.1.1.2.2 a ha
  obtain_dep ⟨m,hm,s⟩ := hw.exists_predecessor_of_mem_of_nonempty zf hk ⟨t,ht⟩
  obtain_dep ⟨g,hg⟩ := eq
  obtainₛ D,cut := ⟪x ∈ A | x ≠ a⟫
  have bd : M.MemberSubset B D :=
    fun x h => (cut x).mpr ⟨sub x h,fun e => miss (e ▸ h)⟩
  have low := ZF.delete_bound_l pairs zf s ⟨f,hf.1⟩ ha cut
  exact ZF.finite_ordinal_not_le_l pairs zf hw k hk m s.predecessor_mem
    (trans Z ⟨g,hg.1⟩ (trans Z le (trans Z (inc Z bd) low)))

end CantorMass
end InfinitaryCombinatorics.CountableSupport

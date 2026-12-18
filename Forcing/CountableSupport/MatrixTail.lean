import MatrixStrong
import ValueSentences

/-! Bounding exceptions on initial segments of a matrix family. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
theoremₛ higher (hw : M.IsOmega w) (fy : func y w w) :
    ∃ z, func z w w ∧ ∀ g, Stem.Matches_d M w g z → ¬Values.Eventually_d M w g y := by
  obtainₛ z,fn,edge := ⟪n ∈ w ↦ v ∈ w | ∃ m, entry_sat_l(n,m,y) ∧
    Formula.satisfies_isSuccessor_iff(v,m)⟫ using pairs
  case total =>
    intro n hn
    obtain_dep ⟨m,hm,nm⟩ := fy.2.2 n hn
    obtain_dep ⟨v,h,_⟩ := hw.1.2 m hm
    exact ⟨v,m,nm,h⟩
  case unique =>
    rintro _ _ _ _ ⟨m,h,r⟩ ⟨l,h',s⟩
    have e := fy.1.2 _ _ _ h h'
    subst l
    exact r.eq Z.1 s
  case bound =>
    rintro n v _ ⟨m,h,s⟩
    obtain_dep ⟨a,t,ha⟩ := hw.1.2 m (fy.output_mem_of_pairMember h)
    exact t.eq Z.1 s ▸ ha
  refine ⟨z,fn,?_⟩
  rintro g hit ⟨k,hk,le⟩
  obtain_dep ⟨n,hn,kn,v,hv,ng,nz⟩ := hit k hk
  obtain_dep ⟨_,m,nm,t⟩ := (edge n v).mp nz
  rcases le n hn kn v m ng nm with e | vm
  · exact KP.mem_irrefl_d kp v (e ▸ t.predecessor_mem)
  exact KP.mem_irrefl_d kp v (((hw.isOrdinal kp).mem hv).transitive m t.predecessor_mem v vm)

theoremₛ two_small (hw : M.IsOmega w) (y z : M.Domain) :
    ∃ Y, (∀ x, M.mem x Y ↔ x = y ∨ x = z) ∧ card Y w := by
  obtainₛ O,empty := ⟪∅[M]⟫
  obtainₛ U,one := ⟪{y,y}⟫
  obtainₛ Y,two := ⟪{y,z}⟫
  have eq x : M.mem x U ↔ x = y := (one x).trans ⟨fun h => h.elim id id,Or.inl⟩
  have u := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty)
    (a := y) (Y := U) fun x => (eq x).trans ⟨Or.inr,fun h => h.resolve_left (empty x)⟩
  have v := ZF.finite_insert_l pairs zf hw u (a := z) (Y := Y) fun x =>
    (two x).trans (or_congr (eq x).symm Iff.rfl)
  exact ⟨Y,two,ZF.finite_countable_l pairs zf hw v⟩

/-- One cutoff works simultaneously for all members of a small
family, on every initial segment of cofinality greater than μ. -/
theoremₛ tail (strong : StrongMatches_d pairs w γ f μ) (sub : M.MemberSubset α γ)
    (cf : M.IsCofinality pairs ν α) (lt : M.mem μ ν) (size : card Y μ)
    (fam : ∀ y, M.mem y Y → func y w w) :
    ∃ a, M.mem a α ∧ ∀ i, M.mem i α → M.mem a i →
      ∀ g, ent i g f → ∀ y, M.mem y Y → Stem.Matches_d M w g y := by
  obtain_dep ⟨I,_,⟨s,hs⟩,good⟩ := strong Y size fam
  obtainₛ J,cutoff := ⟪i ∈ α | i ∈ I⟫
  have below : M.MemberSubset J α := fun i hi => ((cutoff i).mp hi).1
  have exc : M.MemberSubset J I := fun i hi => ((cutoff i).mp hi).2
  obtain_dep ⟨v,hv⟩ := ZF.exists_inclusionInjection zf pairs exc
  have small' := ZF.exists_compositionInjection zf pairs hv hs
  obtain_dep ⟨a,ha,bound⟩ := (ZF.small_subset_bounded_l pairs zf cf below lt small').exists_bound
  obtain_dep ⟨_,seq⟩ := cf.hasCofinalSequence
  refine ⟨a,ha,fun i hi ai => good i (sub i hi) ?_⟩
  intro h
  rcases bound i ((cutoff i).mpr ⟨hi,h⟩) with e | ia
  · exact KP.mem_irrefl_d kp a (e ▸ ai)
  exact KP.mem_irrefl_d kp a ((seq.isLimitOrdinal.1.mem ha).transitive i ia a ai)

end Matrix
end InfinitaryCombinatorics.CountableSupport

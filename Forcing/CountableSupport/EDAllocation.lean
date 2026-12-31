import BoundTable
import HullClosure
import GuardrailCofinal

/-! Reserve the first γ indices for input reals. Limit indices strictly exceed every operand of the coded countable list. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF
local_alias "mark" => Bounding.Mark_d M
variable (M : Structure.{u}) in
set_predicate Room_d / room_m (μ γ I x j) in M :=
  ⟪(∃ i ∈ μ, Bounding.mark_sat_l(I,x,i,j)) ∧ γ ⊆ j ∧
    ∀ h f, kpair_sat_l(x,h,f) → ∀ k n, entry_sat_l(k,n,f) → n ∈ j⟫

/-- The slice with first index x has size μ. In particular it
contains ordinals arbitrarily high in μ. -/
theoremₛ room (big : M.IsCardinal pairs μ) (box : prod B X μ)
    (code : M.IsSetInjectionFromTo pairs I B μ)
    (hx : M.mem x X) (hi : M.mem i μ) :
    ∃ j, M.mem j μ ∧ M.MemberSubset i j ∧ ∃ l, M.mem l μ ∧ mark I x l j := by
  obtainₛ f,fn,law := ⟪l ∈ μ ↦ j ∈ μ | Bounding.mark_sat_l(I,x,l,j)⟫ using pairs
  case total =>
    intro l hl
    obtain_dep ⟨v,tag⟩ := (pairs).total x l
    obtain_dep ⟨j,_,vj⟩ := code.1.2.2 v ((box v).mpr ⟨x,hx,l,hl,tag⟩)
    exact ⟨j,v,tag,vj⟩
  case unique =>
    rintro l _ j p ⟨v,tag,vj⟩ ⟨u,key,up⟩
    have eq := kpair_unique_l M Z.1 tag key
    exact code.1.1.2 v j p vj (eq.symm ▸ up)
  case bound => exact fun _ _ _ ⟨_,_,vj⟩ => code.1.output_mem_of_pairMember vj
  apply Classical.byContradiction
  intro no
  have smaller' : func f μ i := by
    refine ⟨fn.1,fn.2.1,fun l hl => ?_⟩
    obtain_dep ⟨j,hj,lj⟩ := fn.2.2 l hl
    have not' : ¬ M.MemberSubset i j := fun sub => no ⟨j,hj,sub,l,hl,((law l j).mp lj).2⟩
    refine ⟨j,?_,lj⟩
    rcases KP.ordinal_trichotomy_l kp (big.1.mem hi) (big.1.mem hj) with e | ij | ji
    · exact (not' (fun _ h => e ▸ h)).elim
    · exact (not' ((big.1.mem hj).transitive.memberSubset ij)).elim
    exact ji
  refine ZF.cardinal_not_le_member_l pairs zf big hi ⟨f,smaller',?_⟩
  intro l k j lj kj
  obtain_dep ⟨_,v,tag,vj⟩ := (law l j).mp lj
  obtain_dep ⟨_,u,key,uj⟩ := (law k j).mp kj
  have eq := code.2 v u j vj uj
  subst u
  exact (kpair_injective_l M tag key).2

theoremₛ fresh (reg : M.IsRegularCardinal pairs μ) (lt : M.mem w μ) (hg : M.mem γ μ)
    (box : prod B X μ) (code : M.IsSetInjectionFromTo pairs I B μ)
    (hx : M.mem x X) (key : KPair_d M x h f) (seq : func f w μ) :
    ∃ j, M.mem j μ ∧ Room_d M μ γ I x j := by
  obtain_dep ⟨i,hi,bound⟩ := bound_range Z reg lt (reflexive_size Z w) seq
  obtain ⟨m,hm,im,gm⟩ : ∃ m, M.mem m μ ∧ M.MemberSubset i m ∧ M.MemberSubset γ m := by
    rcases KP.ordinal_trichotomy_l kp (reg.1.1.mem hi) (reg.1.1.mem hg) with e | a | a
    · exact ⟨γ,hg,fun _ h => e ▸ h,fun _ => id⟩
    · exact ⟨γ,hg,(reg.1.1.mem hg).transitive.memberSubset a,fun _ => id⟩
    exact ⟨i,hi,fun _ => id,(reg.1.1.mem hi).transitive.memberSubset a⟩
  obtain_dep ⟨j,hj,mj,use⟩ := room Z reg.1 box code hx hm
  refine ⟨j,hj,use,fun t ht => mj t (gm t ht),?_⟩
  intro a g tag
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
  exact fun k n kn => mj n (im n (bound k n kn))

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport

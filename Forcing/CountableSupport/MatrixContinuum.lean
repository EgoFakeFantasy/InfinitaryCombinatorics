import MatrixExponent
import MatrixLCU

/-! The simultaneous matching witness gives the lower bound, including singular lengths. -/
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
theoremₛ beats (kc : M.IsCardinal pairs γ) (wits : Witness_d pairs w γ)
    (mc : M.IsCardinal pairs μ) (sub : M.MemberSubset w μ) (lt : M.mem μ γ)
    (size : card Y μ) (family : ∀ y, M.mem y Y → func y w w) :
    ∃ g, func g w w ∧ ∀ y, M.mem y Y → Stem.Matches_d M w g y := by
  obtain_dep ⟨f,⟨⟨X,fn⟩,read⟩,_,_,law⟩ := wits
  obtain_dep ⟨E,_,small',ok⟩ := law μ lt mc sub Y size family
  have big : ¬card γ μ := fun h => kc.2 μ lt (ZF.equinumerous_of_cardinalLessOrEqual zf pairs
    (ZF.exists_inclusionInjection zf pairs (kc.1.transitive.memberSubset lt)) h)
  obtain_dep ⟨i,hi,out⟩ := fresh Z big small'
  obtain_dep ⟨g,_,ig⟩ := fn.2.2 i hi
  exact ⟨g,read _ _ ig,ok i hi out g ig⟩

/-- If the continuum were smaller, a single real would agree
infinitely often with every real, in particular its own successor. -/
theoremₛ length_bound (hw : M.IsOmega w) (kc : M.IsCardinal pairs γ)
    (wits : Witness_d pairs w γ) (power : M.IsPowerSetOf Y w) : card γ Y := by
  obtain_dep ⟨c,hc⟩ := ZFC.cardinal_rep_l pairs Z Y
  obtain_dep ⟨u,hu⟩ := hc.2
  have goal (sub : M.MemberSubset γ c) : card γ Y := by
    obtain_dep ⟨v,hv⟩ := ZF.exists_inclusionInjection zf pairs sub
    exact ZF.exists_compositionInjection zf pairs hv hu.1
  rcases kc.1.trichotomy Z.1 hc.1.1 (KP.difference_exists_d kp)
      (KP.intersection_exists_d kp γ c) with eq | lt | lt
  · exact goal (fun i hi => (eq i).mp hi)
  · exact goal (hc.1.1.transitive.memberSubset lt)
  obtain_dep ⟨v,hv⟩ := hc.2.symm zf pairs
  obtain_dep ⟨r,hr⟩ := (ZF.cardinalLess_powerSet zf pairs power).1
  have sub : M.MemberSubset w c := by
    rcases (ZF.omega_cardinal_l pairs zf hw).eq_or_mem_of_cardinalLessOrEqual zf pairs hc.1
        (ZF.exists_compositionInjection zf pairs hr hv.1) with e | h
    · exact fun i hi => e ▸ hi
    exact hc.1.1.transitive.memberSubset h
  obtainₛ N,space := ⟪w ⟶ w⟫ using pairs
  obtain_dep ⟨i,hi⟩ := function_space_bound Z hw power space
  obtain_dep ⟨g,fg,test⟩ := beats Z kc wits hc.1 sub lt
    (ZF.exists_compositionInjection zf pairs hi hv.1) (fun y => (space y).mp)
  obtain_dep ⟨z,fz,bad⟩ := higher Z hw fg
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  exact (bad g (test z ((space z).mpr fz))
    ⟨o,ho,fun n _ _ x y nx ny => .inl (fg.1.2 n x y nx ny)⟩).elim

/-- Every old ω-sequence into γ is still a function. The reverse
inclusion need not hold in the extension. -/
theoremₛ sequences_below (hw : M.IsOmega w) (power : M.IsPowerSetOf Y w)
    (len : card γ Y) (seq : ∀ f, M.mem f S → func f w γ) : card S Y := by
  obtainₛ N,space := ⟪w ⟶ γ⟫ using pairs
  obtainₛ A,code := ⟪w ⟶ Y⟫ using pairs
  obtainₛ r,bij := ⟪idₛ(w)⟫ using pairs
  obtain_dep ⟨u,hu⟩ := len
  obtain_dep ⟨v,hv⟩ := ZF.exists_functionSpaceTransportInjection zf pairs space code bij hu
  have refl : card w w := ⟨r,bij.1⟩
  obtain_dep ⟨k,hk⟩ := ZF.power_function_bound_l pairs zf hw
    ⟨ZF.omega_cardinal_l pairs zf hw,refl⟩ refl power code
  obtain_dep ⟨t,ht⟩ := ZF.exists_compositionInjection zf pairs hv hk
  have sub : M.MemberSubset S N := fun f h => (space f).mpr (seq f h)
  obtain_dep ⟨l,hl⟩ := ZF.exists_inclusionInjection zf pairs sub
  exact ZF.exists_compositionInjection zf pairs hl ht

end Matrix
end InfinitaryCombinatorics.CountableSupport

import MatrixPowers
import ChainResult
import MatrixCohenLCU
import MatrixOutcome

/-! The CH instance of the matrix continuum computation and its terminal witnesses. -/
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
theoremₛ continuum_power (hw : M.IsOmega w) (power : M.IsPowerSetOf Y w)
    (count : M.IsCardinalOf pairs k Y) (sp : M.IsFunctionSpace pairs N w k) : card N k := by
  obtainₛ X,space := ⟪w ⟶ Y⟫ using pairs
  have prod := ZF.equinumerous_functionSpace zf pairs sp space
    (Structure.Equinumerous.refl zf pairs w) count.2
  obtain_dep ⟨s,hs⟩ := prod
  have id' : card w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨t,ht⟩ := ZF.power_function_bound_l pairs zf hw ⟨ZF.omega_cardinal_l pairs zf hw,id'⟩
    id' power space
  obtain_dep ⟨r,hr⟩ := ZF.exists_compositionInjection zf pairs hs.1 ht
  obtain_dep ⟨v,hv⟩ := count.2.symm zf pairs
  exact ZF.exists_compositionInjection zf pairs hr hv.1

theoremₛ ch_power (ground : GroundCH_d pairs w k γ Y) (space : M.IsFunctionSpace pairs S w γ) :
    M.IsCardinalOf pairs γ S := by
  obtain ⟨hw,one,two,py,ch⟩ := ground
  obtainₛ N,sp := ⟪w ⟶ k⟫ using pairs
  exact successor_power Z hw (successor_facts Z hw one two).2.2.1 two sp
    (continuum_power Z hw py ch sp) space

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Two_d / two_m () bound in M using I :=
  ⟪∃ w k γ Y, Values.baseValues_sat_l(w,k,γ,Y) ∧ Witness_d(w,γ)⟫

noncomputable def two : Sentence := ⟨two_m,two_m_freeClosed⟩

/-- The same endpoint for *every* generic over a CH ground.
Keep the two Hartogs numbers, the exact size of the reals and
the simultaneous witnesses in that single extension. -/
theoremₛ terminal (ground : GroundCH_d pairs w k γ Y)
    (box : Box pairs w b δ γ W X L F G D V P Q A T t)
    (spec : Cohen_spec_d pairs w P Q) (gen : Generic_d M D V D Ω)
    (C₀ : (large).Models ZFC) : Two_d (pairing C₀) := by
  have row := Box.row Z box
  have cc := Box.ccc Z box
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp row.base (row.top p (gen.proper p hp).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order zf gen gb
  have hw := ground.1
  have one : M.IsHartogsNumber pairs k w := ground.2.1
  have next : M.IsHartogsNumber pairs γ k := ground.2.2.1
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l C₀)) hw
  obtain ⟨wk,kg,_,_,_⟩ := successor_facts Z hw one next
  have big : Ccc_d M pairs k D V D := by
    obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs (one.1.transitive.memberSubset wk)
    intro C ant
    obtain_dep ⟨j,hj⟩ := cc C ant
    exact ZF.exists_compositionInjection zf pairs hj hi
  obtain ⟨first,second,_⟩ := preserve_two Z hw one next row.order
    (ccc_proper_l row.order Z hw cc) big gen gb C₀ e chk full inj nat
  obtain_dep ⟨E,book⟩ := letter_book Z hw spec
  have wits := witness Z box gen e chk full inj C₀ next.1 book
  obtainₛ S,space := ⟪w ⟶ γ⟫ using pairs
  obtain_dep ⟨U,power⟩ := ZF.exists_powerSet (ZFC.models_zf_l C₀) (e w)
  have wg := next.1.transitive k kg w wk
  obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs (next.1.transitive.memberSubset wg)
  obtain_dep ⟨j,hj⟩ := cohen_countable Z hw spec
  exact ⟨e w,e k,e γ,U,⟨nat,first,second,power,continuum Z box gen e chk full inj C₀ gb nat
    ⟨next.isCardinal zf pairs,i,hi⟩ (ZF.exists_compositionInjection zf pairs hj hi) space
    (ch_power Z ground space) wits power⟩,wits⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport

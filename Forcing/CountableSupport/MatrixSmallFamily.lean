import MatrixBuild
import InternalTukey

/-! An internal small range with simultaneous agreement, even on new countable test families. -/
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
/-- Restrict to any uncountable initial segment. The sequence
need not be injective. Its internal range suffices, with one
member simultaneously meeting an arbitrary countable family
of equality tests. -/
theoremₛ small_matching (wits : Witness_d pairs w γ)
    (ok : ord k) (sub : M.MemberSubset k γ) (ne : ¬card k w) :
    ∃ A, card A k ∧ (∀ g, M.mem g A → func g w w) ∧
      ∀ Y, card Y w → (∀ y, M.mem y Y → func y w w) →
        ∃ g, M.mem g A ∧ ∀ y, M.mem y Y → Stem.Matches_d M w g y := by
  obtain_dep ⟨f,⟨⟨S,fn⟩,read⟩,_,strong,_⟩ := wits
  have map : InternalRelation.Maps pairs (fun i => M.mem i γ) (fun g => func g w w) f := by
    refine ⟨⟨γ,S,fn⟩,?_⟩
    intro i hi
    obtain_dep ⟨g,_,ig⟩ := fn.2.2 i hi
    exact ⟨g,read _ _ ig,ig⟩
  obtain_dep ⟨A,size,good,law⟩ := map.image Z ok
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) sub
  refine ⟨A,size,good,?_⟩
  intro Y bound family
  obtain_dep ⟨E,_,exc,hit⟩ := strong Y bound family
  obtain_dep ⟨i,hi,out⟩ := fresh Z ne exc
  obtain_dep ⟨g,_,ig⟩ := fn.2.2 i (sub i hi)
  exact ⟨g,(law g).mpr ⟨i,hi,ig⟩,hit i (sub i hi) out g ig⟩

theoremₛ meeting (hw : M.IsOmega w) (wits : Witness_d pairs w γ)
    (one : M.IsHartogsNumber pairs k w) (sub : M.MemberSubset k γ) :
    ∃ A, card A k ∧ (∀ g, M.mem g A → func g w w) ∧
      ∀ y, func y w w → ∃ g, M.mem g A ∧ Stem.Matches_d M w g y := by
  obtain_dep ⟨A,size,good,test⟩ := small_matching Z wits one.1 sub (one.not_cardinalLessOrEqual kp)
  refine ⟨A,size,good,?_⟩
  intro y fy
  have inf : M.IsInfiniteCardinal pairs w w := ⟨ZF.omega_cardinal_l pairs zf hw,
    ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
  obtain_dep ⟨Y,law,bound⟩ := singleton_small Z hw inf y
  obtain_dep ⟨g,hg,hit⟩ := test Y bound (fun x hx => (law x).mp hx ▸ fy)
  exact ⟨g,hg,hit y ((law y).mpr rfl)⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport

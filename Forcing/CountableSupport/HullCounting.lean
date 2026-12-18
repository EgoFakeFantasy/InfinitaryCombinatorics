import HullSubsets

/-! Counting all small sets of possible arguments in a single stage. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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
theoremₛ compose_size (h : card A B) (g : card B C) : card A C := by
  obtain_dep ⟨f,hf⟩ := h
  obtain_dep ⟨t,ht⟩ := g
  exact ZF.exists_compositionInjection zf pairs hf ht

theoremₛ subset_size (sub : M.MemberSubset A B) (h : card B C) : card A C :=
  compose_size Z (ZF.exists_inclusionInjection zf pairs sub) h

theoremₛ subsets_size (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (big : M.IsInfiniteCardinal pairs w θ) (pow : Capacity_d pairs μ θ)
    (size : card H θ) (pool : Subsets_d pairs μ H P) : card P θ := by
  obtain_dep ⟨U,⟨j,uj⟩,law⟩ := marker Z hw big size H
  obtainₛ X,space := ⟪μ ⟶ U⟫ using pairs
  obtain_dep ⟨T,all,st⟩ := pow
  obtain_dep ⟨d,bijection⟩ := ZF.exists_identityBijection zf pairs μ
  have sx := ZF.exists_functionSpaceTransportInjection zf pairs space all bijection uj
  let ρ := (Definable.nilEnv H).push H
  let φ : BinarySchema 1 := {
    code := closedₛ encode_m (.bound 2) (.bound 1) .newest }
  have rel A f : φ.denote ρ A f ↔ Encode_d M H A f :=
    readₛ encode_sat_l M Z.1 ((ρ.push A).push f)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,read⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := P) (Y := X) (by
    intro A ha
    obtain ⟨sub,sm⟩ := (pool A).mp ha
    obtain_dep ⟨f,ff,ok⟩ := encode Z hw inf sub sm law
    exact ⟨f,(space f).mpr ff,(rel A f).mpr ok⟩)
  refine compose_size Z ?_ (compose_size Z sx st)
  refine ⟨F,fn,fun A B f af bf => Z.1.eq_of_same_members A B ?_⟩
  exact fun y => ((rel A f).mp (read A f af) y).trans ((rel B f).mp (read B f bf) y).symm

end Submatrix
end InfinitaryCombinatorics.CountableSupport

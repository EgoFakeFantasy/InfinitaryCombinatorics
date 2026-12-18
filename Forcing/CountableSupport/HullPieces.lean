import HullThinning

/-! Covers by pieces of prescribed directedness. -/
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
variable (I : kpair_convention_l.Interpretation M) in
/-- A cover by ρ many pieces, each bounding every family of
size at most τ. No common upper bound across different pieces
is part of the definition. -/
set_predicate Pieces_d / pieces_m (S E Y τ ρ) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(Y,ρ) ∧
    (∀ x, x ∈ S ↔ ∃ U ∈ Y, x ∈ U) ∧ ∀ U ∈ Y, Strong_d(τ,U,E)⟫

include Z in
theoremₛ trace_unique (l : Trace_d M D H X) (r : Trace_d M D H Y) : X = Y :=
  Z.1.eq_of_same_members X Y fun x => (l x).trans (r x).symm

theoremₛ one_piece (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ρ)
    (h : Strong_d pairs τ S E) : ∃ Y, Pieces_d pairs S E Y τ ρ := by
  obtain_dep ⟨Y,one,sy⟩ := singleton_small Z hw inf S
  refine ⟨Y,sy,fun x => ⟨fun hx => ⟨S,(one S).mpr rfl,hx⟩,?_⟩,fun U hu => ?_⟩
  · rintro ⟨U,hu,hx⟩
    exact (one U).mp hu ▸ hx
  exact ((one U).mp hu).symm ▸ h

theoremₛ list_orders (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w θ)
    (size : card Y θ) (E : M.Domain) :
    ∃ J, card J θ ∧ ∀ U V, ent U V J ↔ M.mem U Y ∧ V = E := by
  obtain_dep ⟨C,one,sc⟩ := singleton_small Z hw inf E
  obtainₛ J,prod := ⟪Y × C⟫ using pairs
  refine ⟨J,ZF.infinite_product_l pairs zf hw inf size sc prod,fun U V => ⟨?_,?_⟩⟩
  · rintro ⟨z,tag,hz⟩
    obtain_dep ⟨X,hx,T,ht,key⟩ := (prod z).mp hz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
    exact ⟨hx,(one _).mp ht⟩
  rintro ⟨hu,eq⟩
  subst V
  obtain_dep ⟨z,tag⟩ := (pairs).total U E
  exact ⟨z,tag,(prod z).mpr ⟨U,hu,E,(one E).mpr rfl,tag⟩⟩

theoremₛ piece_orders (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w θ)
    (p : Pieces_d pairs S E Y θ ρ) (le : card ρ θ) :
    ∃ J, Orders_d pairs θ J ∧ ∀ U, M.mem U Y → ent U E J := by
  obtain_dep ⟨J,sj,law⟩ := list_orders Z hw inf (compose_size Z p.1 le) E
  refine ⟨J,⟨sj,fun U V uv => ?_⟩,fun U hu => (law U E).mpr ⟨hu,rfl⟩⟩
  obtain ⟨hu,rfl⟩ := (law U V).mp uv
  exact p.2.2 U hu

end Submatrix
end InfinitaryCombinatorics.CountableSupport

import SubmatrixOpposite

/-! Uniform internal codes for subsets of bounded size. -/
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
section
variable (I : kpair_convention_l.Interpretation M)

/-- θ to the power μ is at most θ, phrased without choosing
a cardinal representative for the function space. -/
set_predicate Capacity_d / capacity_m (μ θ) in M using I :=
  ⟪∃ F, Formula.satisfies_isFunctionSpace_iff(F,μ,θ) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(F,θ)⟫

set_predicate Subsets_d / subsets_m (μ H P) in M using I :=
  ⟪∀ A, A ∈ P ↔ A ⊆ H ∧ Formula.satisfies_cardinalLessOrEqual_iff(A,μ)⟫
end

variable (M : Structure.{u}) in
set_predicate Encode_d / encode_m (H A f) in M :=
  ⟪∀ y, y ∈ A ↔ y ∈ H ∧ ∃ i, entry_sat_l(i,y,f)⟫

theoremₛ subsets (μ H : M.Domain) : ∃ P, Subsets_d pairs μ H P := by
  obtainₛ U,pow := ⟪𝒫(H)⟫
  obtainₛ P,law := ⟪A ∈ U | Formula.satisfies_cardinalLessOrEqual_iff(A,μ)⟫ using pairs
  exact ⟨P,fun A => (law A).trans (and_congr (pow A) Iff.rfl)⟩

/-- Add a marker to include the empty subset in the same
enumeration as all the nonempty subsets. -/
theoremₛ marker (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (size : card A μ) (H : M.Domain) :
    ∃ U, card U μ ∧ ∀ y, M.mem y U ↔ M.mem y A ∨ y = H := by
  obtain_dep ⟨B,one,smallB⟩ := singleton_small Z hw inf H
  obtainₛ U,un := ⟪A ∪ B⟫
  exact ⟨U,ZF.infinite_union_two_l pairs zf hw inf size smallB un,
    fun y => (un y).trans (or_congr Iff.rfl (one y))⟩

theoremₛ encode (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (sub : M.MemberSubset A H) (size : card A μ)
    (u : ∀ y, M.mem y U ↔ M.mem y H ∨ y = H) :
    ∃ f, func f μ U ∧ Encode_d M H A f := by
  obtain_dep ⟨B,sb,law⟩ := marker Z hw inf size H
  obtain_dep ⟨f,fn,ran⟩ := onto_of_size Z ((law H).mpr (.inr rfl)) sb
  refine ⟨f,⟨fn.1,fn.2.1,?_⟩,?_⟩
  · intro i hi
    obtain_dep ⟨y,hy,iy⟩ := fn.2.2 i hi
    exact ⟨y,(u y).mpr (((law y).mp hy).imp (sub y) id),iy⟩
  intro y
  constructor
  · intro hy
    exact ⟨sub y hy,(ran y).mp ((law y).mpr (.inl hy))⟩
  rintro ⟨hy,hit⟩
  exact ((law y).mp ((ran y).mpr hit)).resolve_right
    (fun e => KP.mem_irrefl_d kp H (e ▸ hy))

end Submatrix
end InfinitaryCombinatorics.CountableSupport

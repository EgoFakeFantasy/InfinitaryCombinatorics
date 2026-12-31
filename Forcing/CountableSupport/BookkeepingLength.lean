import BookkeepingBlock
import HullClosure

/-! Count all stages by the coordinate rectangle. Every fixed offset yields a cofinal increasing subsequence of stages. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Bookkeeping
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
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
local_alias "times" => M.IsOrdinalMultiplication pairs
local_alias "plus" => M.IsOrdinalAddition pairs
theoremₛ length_size (hw : M.IsOmega w) (big : M.IsInfiniteCardinal pairs w α)
    (inf : M.IsInfiniteCardinal pairs w μ) (size : card μ α) (len : times π α μ) :
    card π α := by
  have oa := big.1.1
  have om := inf.1.1
  obtainₛ X,box := ⟪μ × α⟫ using pairs
  obtainₛ f,fn,read := ⟪i ∈ π ↦ x ∈ X |
    ∃ j k, At_d(α,μ,j,k,i) ∧ kpair_sat_l(x,j,k)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨j,k,a⟩ := (decompose Z oa om len i).mp hi
    obtain_dep ⟨x,tag⟩ := (pairs).total j k
    exact ⟨x,j,k,a,tag⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,a,tag⟩ ⟨_,_,c,tag'⟩
    obtain ⟨rfl,rfl⟩ := unique Z oa om a c
    exact kpair_unique_l M Z.1 tag tag'
  case bound =>
    rintro _ x _ ⟨j,k,a,tag⟩
    exact (box x).mpr ⟨j,a.1,k,a.2.1,tag⟩
  refine compose_size Z ⟨f,fn,?_⟩ (ZF.infinite_product_l pairs zf hw big size
    (reflexive_size Z α) box)
  intro i r x ix rx
  obtain_dep ⟨_,_,_,a,tag⟩ := (read i x).mp ix
  obtain_dep ⟨_,_,_,c,tag'⟩ := (read r x).mp rx
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  exact single Z oa om a c

theoremₛ column (oa : ord α) (lim : M.IsLimitOrdinal μ)
    (len : times π α μ) (hk : M.mem k α) :
    ∃ f, func f μ π ∧ (∀ j i, ent j i f ↔ At_d pairs α μ j k i) ∧
      M.IsCofinalOrdinalSequence pairs f μ π := by
  have op := ZF.ordinalMultiplication_isOrdinal zf pairs oa lim.1 len
  obtainₛ f,fn,read := ⟪j ∈ μ ↦ i ∈ π | At_d(α,μ,j,k,i)⟫ using pairs
  case total => exact fun _ hj => stage Z oa lim.1 hj hk
  case unique => exact fun _ _ _ _ => single Z oa lim.1
  case bound => exact fun j i _ h => (decompose Z oa lim.1 len i).mpr ⟨j,k,h⟩
  have at' j i : ent j i f ↔ At_d pairs α μ j k i :=
    (read j i).trans ⟨And.right,fun a => ⟨a.1,a⟩⟩
  obtainₛ R,ran := ⟪ranₛ(f)⟫
  have sub : M.MemberSubset R π :=
    fun i hi => ((ran i).mp hi).elim fun _ e => fn.output_mem_of_pairMember e
  have co i (hi : M.mem i π) : ∃ r, M.mem r R ∧ M.mem i r := by
    obtain_dep ⟨x,y,c⟩ := (decompose Z oa lim.1 len i).mp hi
    obtain_dep ⟨j,hj,xj⟩ := lim.2.2 x c.1
    obtain_dep ⟨r,_,jr⟩ := fn.2.2 j hj
    exact ⟨r,(ran r).mpr ⟨j,jr⟩,(compare Z oa lim.1 c ((at' j r).mp jr)).mpr (Or.inl xj)⟩
  have seq : M.IsOrdinalValuedSequence pairs f μ :=
    ⟨⟨lim.1,fn.1,fn.2.1⟩,fun _ _ _ e => op.mem (fn.output_mem_of_pairMember e)⟩
  obtain_dep ⟨o,ho⟩ := lim.2.1
  obtain_dep ⟨z,hz,_⟩ := fn.2.2 o ho
  refine ⟨f,fn,at',⟨op,⟨z,hz⟩,fun i hi => (co i hi).elim fun r h => ⟨r,sub r h.1,h.2⟩⟩,
    ⟨seq,?_⟩,⟨op,seq,R,ran,?_⟩,fun _ _ _ e => fn.output_mem_of_pairMember e⟩
  · intro j _ x _ jx i r ji xr
    exact (compare Z oa lim.1 ((at' j i).mp ji) ((at' x r).mp xr)).mpr (Or.inl jx)
  intro i
  exact ⟨co i,fun ⟨r,hr,ir⟩ => op.transitive r (sub r hr) i ir⟩

end Guardrail.Bookkeeping
end InfinitaryCombinatorics.CountableSupport

import SubmatrixOrder

/-! Singleton inputs, function values and collection of small objects. -/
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
/-- Promote bounded fibres of a binary relation to a closure
operation. Its inputs are singletons, so the bound is per fibre. -/
theoremₛ points (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (X Y F : M.Domain)
    (bound : ∀ x, M.mem x X → ∃ A, card A ν ∧ ∀ y, M.mem y Y → ent x y F → M.mem y A) :
    ∃ G, Rule_d pairs ν G ∧ ∀ H, Stable_d pairs ν G H →
      ∀ x, M.mem x X → M.mem x H → ∀ y, M.mem y Y → ent x y F → M.mem y H := by
  obtainₛ P,pow := ⟪𝒫(X)⟫
  obtainₛ W,un := ⟪P ∪ Y⟫
  obtainₛ G,_rel,law := ⟪A, y ∈ W | y ∈ Y ∧ ∃ x ∈ X,
    x ∈ A ∧ (∀ u ∈ A, u = x) ∧ entry_sat_l(x,y,F)⟫ using pairs
  refine ⟨G,?_,fun H stable x hx xh y hy xy => ?_⟩
  · intro A _
    by_cases h : ∃ y, ent A y G
    · obtain_dep ⟨y,ay⟩ := h
      obtain_dep ⟨_,_,_,x,hx,_,one,_⟩ := (law A y).mp ay
      obtain_dep ⟨U,size,ok⟩ := bound x hx
      refine ⟨U,size,fun z az => ?_⟩
      obtain_dep ⟨_,_,hz,t,_,ta,_,tz⟩ := (law A z).mp az
      exact ok z hz (one t ta ▸ tz)
    exact ⟨ν,ZF.exists_inclusionInjection zf pairs (fun _ a => a),fun y ay => (h ⟨y,ay⟩).elim⟩
  obtain_dep ⟨A,one,sm⟩ := singleton_small Z hw inf x
  have ap := (pow A).mpr (fun u hu => ((one u).mp hu).symm ▸ hx)
  exact stable A (fun u hu => ((one u).mp hu).symm ▸ xh) sm y
    ((law A y).mpr ⟨(un A).mpr (.inl ap),(un y).mpr (.inr hy),hy,
      x,hx,(one x).mpr rfl,fun u => (one u).mp,xy⟩)

theoremₛ values (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (fn : func f X Y) :
    ∃ G, Rule_d pairs ν G ∧ ∀ H, Stable_d pairs ν G H →
      ∀ x y, M.mem x H → ent x y f → M.mem y H := by
  have bound x (hx : M.mem x X) : ∃ A, card A ν ∧
      ∀ y, M.mem y Y → ent x y f → M.mem y A := by
    obtain_dep ⟨z,_,xz⟩ := fn.2.2 x hx
    obtain_dep ⟨A,one,sm⟩ := singleton_small Z hw inf z
    exact ⟨A,sm,fun y _ xy => (one y).mpr (fn.1.2 x y z xy xz)⟩
  obtain_dep ⟨G,r,h⟩ := points Z hw inf X Y f bound
  exact ⟨G,r,fun H stable x y hx xy => h H stable x (fn.input_mem_of_pairMember xy)
    hx y (fn.output_mem_of_pairMember xy) xy⟩

/-- Close under taking a small subset as a single element,
but only for the specified stock. -/
theoremₛ collect (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (P : M.Domain) :
    ∃ F, Rule_d pairs ν F ∧ ∀ H, Stable_d pairs ν F H →
      ∀ t, M.mem t P → card t ν → M.MemberSubset t H → M.mem t H := by
  obtainₛ f,fn,law := ⟪t ∈ P ↦ y ∈ P | y = t⟫ using pairs
  exact ⟨f,functional Z hw inf fn.1,fun H stable t ht sm sub =>
    stable t sub sm t ((law t t).mpr ⟨ht,rfl⟩)⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport

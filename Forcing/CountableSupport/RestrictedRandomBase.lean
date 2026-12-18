import RestrictedRandomTail

/-! Only countably many tail complements per prescribed code are needed besides the clopens. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Random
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
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Prediction
open DiagramCodes InternalRelation
open CantorMass
theoremₛ basis (hw : M.IsOmega w) (py : M.IsPowerSetOf T w)
    (alpha : RandomCode.Alphabet_d pairs w E)
    (inf : M.IsInfiniteCardinal pairs w μ) (sz : card S μ)
    (reals : ∀ f, M.mem f S → func f w w) :
    ∃ B, card B μ ∧ (∀ X, M.mem X B → Meas_d pairs w T X) ∧
      (∀ X, Clopen_d M w T X → M.mem X B) ∧
      ∀ f, M.mem f S → ∀ k, M.mem k w → ∀ X, Safe_d pairs w T E f k X → M.mem X B := by
  obtainₛ R,rect := ⟪S × w⟫ using pairs
  obtainₛ U,pow := ⟪𝒫(T)⟫
  obtainₛ g,fn,edge := ⟪r ∈ R ↦ X ∈ U | ∃ f k, kpair_sat_l(r,f,k) ∧
    Safe_d(w,T,E,f,k,X)⟫ using pairs
  case total =>
    intro r hr
    obtain_dep ⟨f,hf,k,hk,key⟩ := (rect r).mp hr
    obtain_dep ⟨X,_,read,_⟩ := safe Z hw py alpha (reals f hf) hk
    exact ⟨X,f,k,key,read⟩
  case unique =>
    rintro r _ X Y ⟨f,k,a,l⟩ ⟨h,m,b,d⟩
    obtain ⟨rfl,rfl⟩ := pairs.injective a b
    exact Z.1.eq_of_same_members X Y fun x => (l x).trans (d x).symm
  case bound => exact fun _ X _ ⟨_,_,_,h⟩ => (pow X).mpr fun x hx => ((h x).mp hx).1
  obtainₛ V,ran := ⟪ranₛ(g)⟫
  obtain_dep ⟨C,book⟩ := CantorMass.book Z w T
  obtainₛ B,un := ⟪C ∪ V⟫
  have cx := compose_size Z (countable_book Z hw py book) inf.2
  have rx := ZF.infinite_product_l pairs zf hw inf sz inf.2 rect
  have vx := small_range Z inf.1.1 rx fn.1 fn.2.1 ran
  refine ⟨B,ZF.infinite_union_two_l pairs zf hw inf cx vx un,?_,
    fun X cl => (un X).mpr (.inl ((book X).mpr cl)),?_⟩
  · intro X hx
    rcases (un X).mp hx with xc | xv
    · exact meas_open Z hw py (open_of_clopen ((book X).mp xc))
    obtain_dep ⟨r,rx⟩ := (ran X).mp xv
    obtain_dep ⟨hr,f,k,key,_⟩ := (edge r X).mp rx
    obtain_dep ⟨h,hh,m,hm,tag⟩ := (rect r).mp hr
    obtain ⟨rfl,rfl⟩ := pairs.injective key tag
    obtain_dep ⟨Y,_,read,_,_,meas⟩ := safe Z hw py alpha (reals f hh) hm
    have eq := fn.1.2 r Y X ((edge r Y).mpr ⟨hr,f,k,key,read⟩) rx
    exact eq ▸ meas
  intro f hf k hk X read
  obtain_dep ⟨r,key⟩ := pairs.total f k
  exact (un X).mpr (.inr ((ran X).mpr
    ⟨r,(edge r X).mpr ⟨(rect r).mpr ⟨f,hf,k,hk,key⟩,f,k,key,read⟩⟩))

end Guardrail.Random
end InfinitaryCombinatorics.CountableSupport

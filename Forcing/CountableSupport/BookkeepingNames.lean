import BookkeepingCofinality
import NiceValues
import GuardrailPool

/-! Bound the pool before choosing the iterands and read all terminal subsets using only conditions from this pool. -/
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
theoremₛ row_size (hw : M.IsOmega w) (big : M.IsInfiniteCardinal pairs w α)
    (len : card δ α) (size : card P α) (rows : Rows_d pairs w b P δ E) : card E α := by
  obtainₛ B,one := ⟪{b}⟫
  obtain_dep ⟨C,checks,_⟩ := check_image_l zf ((one b).mpr rfl) P
  obtainₛ Y,box := ⟪δ × C⟫ using pairs
  have sy := ZF.infinite_product_l pairs zf hw big len
    (compose_size Z (Matrix.checks_small Z checks) size) box
  obtain_dep ⟨U,finset,su⟩ := ZF.finite_family_space_l pairs zf hw big sy
  apply subset_size Z _ su
  intro p hp
  obtain ⟨row,sm,labels⟩ := (rows p).mp hp
  refine (finset p).mpr ⟨?_,sm⟩
  intro v hv
  obtain_dep ⟨i,s,tag,z,hz,cs⟩ := labels v hv
  exact (box v).mpr ⟨i,row.domain i s ⟨v,tag,hv⟩,s,(checks s).mpr ⟨z,hz,cs⟩,tag⟩

theoremₛ names (hw : M.IsOmega w) (big : M.IsInfiniteCardinal pairs w α)
    (inf : M.IsInfiniteCardinal pairs w ν) (cap : Capacity_d pairs ν α)
    (sx : card E α) (sn : card N α) (b : M.Domain) :
    ∃ L, Submatrix.Pool_d pairs ν b E N L ∧ card L α := by
  obtainₛ B,one := ⟪{b}⟫
  obtain_dep ⟨C,checks,_⟩ := check_image_l zf ((one b).mpr rfl) N
  obtainₛ X,box := ⟪C × E⟫ using pairs
  have size := ZF.infinite_product_l pairs zf hw big
    (compose_size Z (Matrix.checks_small Z checks) sn) sx box
  obtain_dep ⟨U,all⟩ := subsets Z ν X
  obtainₛ L,cut' := ⟪t ∈ U | simple_sat_l(b,E,N,t)⟫
  refine ⟨L,fun t => (cut' t).trans ?_,
    subset_size Z (fun t ht => ((cut' t).mp ht).1) (subsets_size Z hw inf big cap size all)⟩
  exact ⟨fun h => ⟨h.2,((all t).mp h.1).2⟩,fun h =>
    ⟨(all t).mpr ⟨simple_product Z h.1 checks box,h.2⟩,h.1⟩⟩

/-- Even if x only happens to be a subset here, it has a small
name using coefficients in the prescribed dense suborder. -/
theoremₛ onto_in (O : order D V D) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (hw : M.IsOmega w) (hb : M.mem b D) (inf : M.IsInfiniteCardinal pairs w ν)
    (cc : Ccc_d M pairs ν D V D) (size : card N ν)
    (dense : Dense_set_d M D V D U)
    {x : (large).Domain} (sub : (large).MemberSubset x (e N)) :
    ∃ r, Nice_d pairs ν b U N r ∧ Qval_d M D V D Ω r x := by
  obtain_dep ⟨t,nt,vt⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := Ω) x
  obtain_dep ⟨F,r,tab,read,h⟩ := pack_in Z hw O hb dense inf cc size t
  have s := enlarge Z (show M.MemberSubset U D from fun p hp => (dense.1 p hp).1) h
  exact ⟨r,h,same_value Z O gen e chk full hb s.1 (same Z O hb nt tab read) vt sub⟩

end Guardrail.Bookkeeping
end InfinitaryCombinatorics.CountableSupport

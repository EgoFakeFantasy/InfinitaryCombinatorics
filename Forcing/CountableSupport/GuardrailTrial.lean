import GuardrailLists
import GuardrailPress
import GuardrailBounded

/-! Read off exactly the assigned letter and its finite support. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
include Z in
theoremₛ sheet_iff (sheet : Sheet_d M w b P X i S)
    (hy : M.mem y X) (hk : M.mem k w) (hz : M.mem z P) :
    Bounding.Mark_d M S y k z ↔ Label_d M b y i k z := by
  constructor
  · rintro ⟨a,key,az⟩
    obtain_dep ⟨_,u,_,v,_,tag,read⟩ := (sheet a z).mp az
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    exact read
  intro h
  obtain_dep ⟨a,tag⟩ := (pairs).total y k
  exact ⟨a,tag,(sheet a z).mpr ⟨hz,y,hy,k,hk,tag,h⟩⟩

theoremₛ label_unique (rows : Rows_d pairs w b P δ E) (fn : func y w E)
    (l : Label_d M b y i k p) (r : Label_d M b y i k q) : p = q := by
  obtain_dep ⟨a,s,ka,is',cs⟩ := l
  obtain_dep ⟨c,u,kc,iu,cu⟩ := r
  have eq := fn.1.2 k a c ka kc
  subst c
  have same := ((rows a).mp (fn.output_mem_of_pairMember ka)).1.functional i s u is' iu
  subst u
  exact check_injective_l M Z.1 (check_ind_l M zf) (KP.exists_pair kp) b p q s cs cu

theoremₛ single (rows : Rows_d pairs w b P δ E) (cat : Catalog_d pairs w E T Q h X)
    (sheet : Sheet_d M w b P X i S) : Single_d M w X P S :=
  fun y hy _ hk _ hp _ hq l r => label_unique Z rows ((cat y).mp hy).1
    ((sheet_iff Z sheet hy hk hp).mp l) ((sheet_iff Z sheet hy hk hq).mp r)

theoremₛ trials_thin (hw : M.IsOmega w)
    (rows : Rows_d pairs w b P δ E) (paint : Tint_d M b P E Y C T Q)
    (cat : Catalog_d pairs w E T Q h X) (book : Sheets_d M w b P δ X J) :
    Thin_d pairs w δ X J := by
  intro y hy k hk
  have fn := ((cat y).mp hy).1
  obtain_dep ⟨p,hp,kp'⟩ := fn.2.2 k hk
  obtain_dep ⟨H,fh,dom⟩ := finite_rows Z hw rows paint p hp
  refine ⟨H,fh,?_⟩
  intro a tag i hi z az
  obtain_dep ⟨S,sect,sheet⟩ := book i hi
  obtain_dep ⟨_,u,_,v,_,tag',q,s,vq,is',_⟩ := (sheet a z).mp ((sect a z).mp az)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  have eq := fn.1.2 _ _ _ kp' vq
  subst q
  exact (dom i).mpr ((paint.1 p hp i).mpr ⟨s,is'⟩)

end Guardrail
end InfinitaryCombinatorics.CountableSupport

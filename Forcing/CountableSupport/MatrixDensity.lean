import MatrixPure

/-! Counting the dense checked suborder in an arbitrary constant product. -/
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
theoremₛ checks_small (law : ∀ s, M.mem s S ↔ ∃ p, M.mem p P ∧ Check_d M b p s) :
    card S P := by
  obtainₛ g,fn,edge := ⟪s ∈ S ↦ p ∈ P | p ∈ P ∧ check_sat_l(b,p,s)⟫ using pairs
  case unique =>
    exact fun s _ p q h k =>
      check_injective_l M Z.1 (check_ind_l M zf) (KP.exists_pair kp) b p q s h.2 k.2
  exact ⟨g,fn,fun x y p xp yp => check_unique_l M Z.1 (check_ind_l M zf) b p x y
    ((edge _ _).mp xp).2.2 ((edge _ _).mp yp).2.2⟩

variable (box : Box pairs w b δ γ W X L F G D V P Q A T t)
include box

/-- A single counting bound for every column, including limit
columns of countable cofinality. Only the coordinate set and the
ground poset, never the hierarchy of mixed names, are counted. -/
theoremₛ density (inf : M.IsInfiniteCardinal pairs w μ) (size : card P μ)
    (len : card α μ) (hb : ent α B F) (hr : ent α R G) :
    ∃ E, M.MemberSubset E B ∧ card E μ ∧
      ∀ x, M.mem x B → ∃ y, Below_d M B R B y x ∧ M.mem y E := by
  have sys := ((box.matrix.2.2.1 W F G).mp box.top).2.1
  have stage := sys.stages α B R hb hr
  have hw := box.omega
  obtain_dep ⟨S,law,_⟩ := check_image_l zf stage.base P
  obtain_dep ⟨g,sg⟩ := checks_small Z law
  obtain_dep ⟨u,su⟩ := size
  obtainₛ N,prod' := ⟪α × S⟫ using pairs
  have count := ZF.infinite_product_l pairs zf hw inf len
    (ZF.exists_compositionInjection zf pairs sg su) prod'
  obtain_dep ⟨Y,all',v,sv⟩ := ZF.finite_family_space_l pairs zf hw inf count
  obtainₛ E,choose := ⟪x ∈ B | Pure_d(w,b,P,x)⟫ using pairs
  have sub : M.MemberSubset E Y := by
    intro x hx
    obtain_dep ⟨xb,finite,read⟩ := (choose x).mp hx
    refine (all' x).mpr ⟨?_,finite⟩
    intro y hy
    obtain_dep ⟨i,s,tag,c⟩ := read y hy
    exact (prod' y).mpr ⟨i,(stage.rows x xb).domain i s ⟨y,tag,hy⟩,s,(law s).mpr c,tag⟩
  obtain_dep ⟨l,sl⟩ := ZF.exists_inclusionInjection zf pairs sub
  refine ⟨E,fun x hx => ((choose x).mp hx).1,ZF.exists_compositionInjection zf pairs sl sv,?_⟩
  intro x hx
  obtain_dep ⟨y,hy,pur,yx⟩ := pure_column Z box ((sys.conditions.2.2 α).mpr ⟨B,hb⟩) B R hb hr x hx
  exact ⟨y,⟨hy,nz Z hy,yx⟩,(choose y).mpr ⟨hy,pur⟩⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport

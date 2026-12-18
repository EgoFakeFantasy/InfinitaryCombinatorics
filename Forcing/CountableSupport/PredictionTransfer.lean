import PredictionGood
import PreliminaryBand

/-! Read two LCU sequences and a small-family bound through the same relational presentation. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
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
open Escape
local_alias "says" => Escape.Says_d M
open DiagramCodes InternalRelation
/-- An internally indexed family in a relational system, with one strict
cutoff per opponent. Its range need not exhaust the left domain. -/
def Tail (I₀ : kpair_convention_l.Interpretation M) (S₀ : InternalRelation M) (κ : M.Domain) : Prop :=
  ∃ f, (∃ C, M.IsSetFunctionFromTo I₀ f κ C) ∧
    (∀ i x, Entry_d M i x f → S₀.left x) ∧
    ∀ y, S₀.right y → ∃ a, M.mem a κ ∧ ∀ i, M.mem i κ → M.mem a i →
      ∀ x, Entry_d M i x f → ¬ S₀.holds x y

variable {S₀ : InternalRelation M}

theoremₛ transfer (reduce : S₀.Reduces (Cones.system M X Y R) pairs)
    (win : Tail pairs S₀ κ) : Cones.LCU_d pairs X Y R κ := by
  obtain_dep ⟨u,v,⟨⟨D,E,fu⟩,total⟩,right,law⟩ := reduce
  obtain_dep ⟨f,⟨C,fn⟩,left,ok⟩ := win
  obtainₛ g,fg,read := ⟪i ∈ κ ↦ z ∈ X | ∃ x, entry_sat_l(i,x,f) ∧ entry_sat_l(x,z,u)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨x,_,ix⟩ := fn.2.2 i hi
    obtain_dep ⟨z,_,xz⟩ := total x (left i x ix)
    exact ⟨z,x,ix,xz⟩
  case unique =>
    rintro i _ a b ⟨x,ix,xa⟩ ⟨y,iy,yb⟩
    have eq := fn.1.2 i x y ix iy
    subst y
    exact fu.1.2 x a b xa yb
  case bound =>
    rintro i z _ ⟨x,ix,xz⟩
    obtain_dep ⟨t,ht,xt⟩ := total x (left i x ix)
    exact fu.1.2 x t z xt xz ▸ ht
  refine ⟨g,fg,fun y hy => ?_⟩
  obtain_dep ⟨s,hs,ys⟩ := right.2 y hy
  obtain_dep ⟨a,ha,tail⟩ := ok s hs
  refine ⟨a,ha,fun i hi ai z _ iz r => ?_⟩
  obtain_dep ⟨_,x,ix,xz⟩ := (read i z).mp iz
  exact tail i hi ai x ix (law x z y s (left i x ix) hy xz ys r)

theoremₛ band {ψ₀ : BinarySchema 1} (present : Presents Z ψ₀ c N L S₀)
    (o : ord β) (bound : S₀.dual.Below pairs β)
    (a : Tail pairs S₀ α) (b : Tail pairs S₀ τ) :
    Band_d pairs ψ₀ c N L α τ β := by
  obtainₛ X,px := ⟪𝒫(N)⟫
  obtainₛ Y,py := ⟪𝒫(L)⟫
  obtain_dep ⟨R,code⟩ := graph Z ψ₀ c X Y
  obtain ⟨back,fwd⟩ := present X Y R px py code
  refine ⟨X,Y,R,px,py,code,?_,transfer Z fwd a,transfer Z fwd b⟩
  rintro ⟨D,size,sub,no⟩
  obtain_dep ⟨y,hy,hit⟩ := back.dual.below Z o bound D size sub
  obtain_dep ⟨x,hx,bad⟩ := no y hy
  exact hit x hx bad

theoremₛ domination_tail (esc : Escapes_d pairs w κ f) :
    Tail pairs (WidthCoding.functions pairs w (Values.Eventually_d M w)) κ :=
  ⟨f,esc.1.1,esc.1.2,esc.2⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport

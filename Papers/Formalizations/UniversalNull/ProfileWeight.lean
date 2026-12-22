import Formalizations.UniversalNull.ProfileCounts

/-! Internal graph for sums of two scaled columns and a constant.
This one comparison will transport the inequalities for order, addition,
and change of mesh. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {hw : M.IsOmega w} {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)

set_predicate Weight_d / weight_m (f n k g m l c D x) in M using K₀ :=
  ⟪∃ a b d y v u t, total_sat_l(D,f,n,a) ∧ total_sat_l(D,g,m,b) ∧
    Formula.satisfies_isCardinalOf_iff(d,D) ∧
    Formula.satisfies_isCardinalMultiplication_iff(y,a,k) ∧
    Formula.satisfies_isCardinalMultiplication_iff(v,b,l) ∧
    Formula.satisfies_isCardinalMultiplication_iff(u,d,c) ∧
    Formula.satisfies_isCardinalAddition_iff(t,y,v) ∧
    Formula.satisfies_isCardinalAddition_iff(x,t,u)⟫

set_predicate WeightBound_d / weightBound_m (J f n k g m l c F u i G v j d D) in M using K₀ :=
  ⟪D ⊆ J → ∀ x y, Weight_d(f,n,k,g,m,l,c,D,x) → Weight_d(F,u,i,G,v,j,d,D,y) →
      Formula.satisfies_cardinalLessOrEqual_iff(x,y)⟫
end

variable (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g)
    (n k m l c : Mesh Z hw) (sub : M.MemberSubset D J) (fd : fin D)

def weight : Mesh Z hw := total Z pf n sub fd * k + total Z pg m sub fd * l + size Z hw fd * c

theoremₛ weight_spec :
    Weight_d pairs f n.val k.val g m.val l.val c.val D (weight Z pf pg n k m l c sub fd).val :=
  ⟨_,_,_,_,_,_,_,total_spec Z pf n sub fd,total_spec Z pg m sub fd,size_spec (Z := Z) (hw := hw) fd,
    mul_spec _ k,mul_spec _ l,mul_spec _ c,sum_spec _ _,sum_spec _ _⟩

theoremₛ weight_eq (h : Weight_d pairs f n.val k.val g m.val l.val c.val D x) :
    (weight Z pf pg n k m l c sub fd).val = x := by
  obtain ⟨a,b,d,y,v,u,t,ta,tb,dc,ya,vb,ud,ty,xt⟩ := h
  have ea := total_eq Z pf n sub fd ta
  have eb := total_eq Z pg m sub fd tb
  have sz := size_spec (Z := Z) (hw := hw) fd
  have ed := dc.1.eq_of_equinumerous zf pairs sz.1 (dc.2.trans zf pairs (sz.2.symm zf pairs))
  subst a b d
  have ey := Structure.IsCardinalMultiplication.eq zf pairs ya (mul_spec (total Z pf n sub fd) k)
  have ev := Structure.IsCardinalMultiplication.eq zf pairs vb (mul_spec (total Z pg m sub fd) l)
  have eu := Structure.IsCardinalMultiplication.eq zf pairs ud (mul_spec (size Z hw fd) c)
  subst y v u
  have et := Structure.IsCardinalAddition.eq zf pairs ty
    (sum_spec (total Z pf n sub fd*k) (total Z pg m sub fd*l))
  subst t
  exact Structure.IsCardinalAddition.eq zf pairs (sum_spec
    (total Z pf n sub fd*k + total Z pg m sub fd*l) (size Z hw fd*c)) xt

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

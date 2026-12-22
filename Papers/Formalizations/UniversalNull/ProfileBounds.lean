import Formalizations.UniversalNull.ProfileCompare

/-! Comparing totals on different meshes. An index k at mesh n is
eligible if k/n lies below the upper estimates at every precision. -/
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

theoremₛ total_cross (p : Profile_d pairs w J f) (n m : Mesh Z hw)
    (sub : M.MemberSubset D J) (fd : fin D) :
    total Z p n sub fd * m ≤ (total Z p m sub fd + size Z hw fd)*n := by
  have h := sum_bound Z p p p p n m n 0 0 m n m 0 n sub fd (by
    intro j hj
    simp only [mul_zero,add_zero]
    simpa only [term,add_mul,one_mul] using coherent (voter_real Z p hj) n m)
  rw [add_mul]
  simpa only [mul_zero,add_zero] using h

theoremₛ total_le (p : Profile_d pairs w J f) (n : Mesh Z hw)
    (sub : M.MemberSubset D J) (fd : fin D) : total Z p n sub fd ≤ size Z hw fd*n := by
  have h := sum_bound Z p p p p n 1 n 0 0 n 0 n 0 n sub fd (by
    intro j hj
    simpa only [mul_one,mul_zero,add_zero,zero_add] using term_le Z p n hj)
  simpa only [mul_one,mul_zero,add_zero,zero_add] using h

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Scaled_d / scaled_m (f n k m D) in M using K₀ :=
  ⟪∃ u d x y, total_sat_l(D,f,m,u) ∧ Formula.satisfies_isCardinalOf_iff(d,D) ∧
    Formula.satisfies_isCardinalAddition_iff(x,u,d) ∧
    Formula.satisfies_isCardinalMultiplication_iff(y,k,m) ∧ atLeast_sat_l(n,y,d,x)⟫

set_predicate Eligible_d / eligible_m (w H f n k) in M using K₀ :=
  ⟪(k ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(k,n)) ∧
    ∀ m ∈ w, ∃ W ∈ H, ∀ D ∈ W, Scaled_d(f,n,k,m,D)⟫

set_predicate Largest_d / largest_m (w H f n k) in M using K₀ :=
  ⟪Eligible_d(w,H,f,n,k) ∧ ∀ l, Eligible_d(w,H,f,n,l) →
    l ∈ k ∨ Formula.satisfies_extensionalEq_iff_eq(l,k)⟫

set_predicate Mean_d / mean_m (w H f r) in M using K₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(r,w,w) ∧
    ∀ n k, entry_sat_l(n,k,r) → Largest_d(w,H,f,n,k)⟫
end

theoremₛ scaled_iff (p : Profile_d pairs w J f) (n k m : Mesh Z hw)
    (sub : M.MemberSubset D J) (fd : fin D) :
    Scaled_d pairs f n.val k.val m.val D ↔
      k*m*size Z hw fd ≤ n*(total Z p m sub fd + size Z hw fd) := by
  let s := total Z p m sub fd
  let d := size Z hw fd
  have hd := size_spec (Z := Z) (hw := hw) fd
  have r := at_least n (k*m) d.small (s+d).small
  rw [size_self,size_self] at r
  constructor
  · rintro ⟨u,b,x,y,hu,hb,hx,hy,le⟩
    have eu := total_eq Z p m sub fd hu
    have eb := hb.1.eq_of_equinumerous zf pairs hd.1 (hb.2.trans zf pairs (hd.2.symm zf pairs))
    subst u b
    have ex := Structure.IsCardinalAddition.eq zf pairs hx (sum_spec s d)
    have ey := Structure.IsCardinalMultiplication.eq zf pairs hy (mul_spec k m)
    subst x y
    exact r.mp le
  exact fun h => ⟨_,_,_,_,total_spec Z p m sub fd,hd,sum_spec s d,mul_spec k m,r.mpr h⟩

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

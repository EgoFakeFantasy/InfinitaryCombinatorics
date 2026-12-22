import Formalizations.UniversalNull.FastProjection
import Formalizations.UniversalNull.FastLift

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion
open Support
variable (alg : BooleanZF.Cba_d pairs D V z)
local_alias "lte" => alg.order.trans
local_alias "reflD" => alg.order.refl
local_alias "nn" => fun x => M.mem x D ∧ x ≠ z
variable {Φ Ψ Λ : M.Domain}

include alg in
theoremₛ below_sup (sub : M.MemberSubset I D) (sup : BooleanZF.Bsup_d pairs D V I Y)
    (hx : M.mem x D) (nx : x ≠ z) (xy : ent x Y V) :
    ∃ y, M.mem y I ∧ ∃ r, M.mem r D ∧ r ≠ z ∧ ent r x V ∧ ent r y V := by
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨a,neg⟩ := alg.imp x z hx alg.bot_mem
  have ya : ent Y a V := by
    apply sup.2.2 a neg.1
    intro y hy
    obtain_dep ⟨r,meet⟩ := alg.meet y x (sub _ hy) hx
    obtain_dep ⟨ry,rx⟩ := BooleanZF.meet_bounds_d pairs alg.order meet
    have eq : r = z := Classical.byContradiction fun nr => no ⟨y,hy,r,meet.1,nr,rx,ry⟩
    exact (neg.adjoint_l pairs alg.order (sub _ hy) meet).mpr (eq ▸ alg.order.refl z alg.bot_mem)
  exact nx (alg.toBoolean_d.disjoint_l pairs hx hx neg (alg.order.refl x hx)
    ((lte) x Y a hx sup.1 neg.1 xy ya))

section
variable (M : Structure.{u})
set_predicate Response_d / response_m (V U Φ H i m x) in M :=
  ⟪∃ u ∈ U, answer_sat_l(H,i,m,u) ∧ ∃ y, entry_sat_l(u,y,Φ) ∧ entry_sat_l(x,y,V)⟫

/-- The bound is imposed only where some answer can be given. This also
accounts for the open part on which the entire row is missing. -/
set_predicate Limited_d / limited_m (w D V z U Φ H i n Y) in M :=
  ⟪∀ x ∈ D, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) → entry_sat_l(x,Y,V) →
    (∃ m ∈ w, Response_d(V,U,Φ,H,i,m,x)) →
    ∃ r ∈ D, ¬ Formula.satisfies_extensionalEq_iff_eq(r,z) ∧ entry_sat_l(r,x,V) ∧
      ∃ j ∈ w, j ⊆ n ∧ Response_d(V,U,Φ,H,i,j,r)⟫

set_predicate LimitAt_d / limitAt_m (w D V z U Φ H i n Y) in M :=
  ⟪Y ∈ D ∧ Limited_d(w,D,V,z,U,Φ,H,i,n,Y) ∧
    ∀ X ∈ D, Limited_d(w,D,V,z,U,Φ,H,i,n,X) → entry_sat_l(X,Y,V)⟫
end

variable (into : ∀ u y, ent u y Φ → M.mem y D)
include alg into in
theoremₛ response_down (hx : M.mem x D) (hy : M.mem y D) (yx : ent y x V)
    (ans : Response_d M V U Φ H i m x) : Response_d M V U Φ H i m y := by
  obtain_dep ⟨u,hu,a,j,uj,xj⟩ := ans
  exact ⟨u,hu,a,j,uj,(lte) y x j hy hx (into _ _ uj) yx xj⟩

include alg into in
theoremₛ limit_at (w H U i n : M.Domain) : ∃ Y, LimitAt_d M w D V z U Φ H i n Y := by
  obtainₛ I,cut := ⟪X ∈ D | limited_sat_l(w,D,V,z,U,Φ,H,i,n,X)⟫
  have sub : M.MemberSubset I D := fun X h => ((cut X).mp h).1
  obtain_dep ⟨Y,sup⟩ := alg.sup I sub
  refine ⟨Y,sup.1,?_,fun X hx h => sup.2.1 X ((cut X).mpr ⟨hx,h⟩)⟩
  rintro x hx nx xy ⟨m,hm,a⟩
  obtain_dep ⟨y,hy,r,hr,nr,rx,ry⟩ := below_sup Z alg sub sup hx nx xy
  obtain_dep ⟨s,hs,ns,sr,ans⟩ := ((cut _).mp hy).2 _ hr nr ry
    ⟨m,hm,response_down Z alg into hx hr rx a⟩
  exact ⟨s,hs,ns,(lte) s r x hs hr hx sr rx,ans⟩

theoremₛ limit_grows (one : LimitAt_d M w D V z U Φ H i m X)
    (two : LimitAt_d M w D V z U Φ H i n Y) (inc : M.MemberSubset m n) : ent X Y V := by
  apply two.2.2 X one.1
  intro x hx nx xx possible
  obtain_dep ⟨r,hr,nr,rx,j,hj,jm,ans⟩ := one.2.1 x hx nx xx possible
  exact ⟨r,hr,nr,rx,j,hj,fun t h => inc _ (jm t h),ans⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

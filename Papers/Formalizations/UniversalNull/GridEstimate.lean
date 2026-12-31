import Formalizations.UniversalNull.GridInsert
import Formalizations.UniversalNull.ProfileInsert

/-! Sum a uniform digit error over a finite set by internal induction. No external enumeration of the rows is used. -/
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
variable {w P X T R b D V k l m n i j q r f g h x y a c d s t : M.Domain}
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
open YesMetaZFC.SetTheory.Internal
variable (p : Profiles_d pairs w I J G) (n : Mesh Z hw)
    (ei : M.MemberSubset E I) (dj : M.MemberSubset D J) (fe : fin E) (fd : fin D)

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate WithinGap_d / withinGap_m (a b c) in M using K₀ :=
  ⟪∃ u v, Formula.satisfies_isCardinalAddition_iff(u,a,c) ∧
    Formula.satisfies_isCardinalAddition_iff(v,b,c) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(a,v) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(b,u)⟫

set_predicate EstimateSum_d / estimateSum_m (E c a n G D f I) bound in M using K₀ :=
  ⟪E ⊆ I → ∃ x y d u v, total_sat_l(E,f,n,x) ∧ gridTotal_sat_l(E,D,G,n,y) ∧
    Formula.satisfies_isCardinalOf_iff(d,E) ∧
    Formula.satisfies_isCardinalMultiplication_iff(u,x,a) ∧
    Formula.satisfies_isCardinalMultiplication_iff(v,d,c) ∧ WithinGap_d(u,y,v)⟫
end

theoremₛ gap_iff (a b c : Mesh Z hw) : WithinGap_d pairs a.val b.val c.val ↔ Near a b c := by
  constructor
  · rintro ⟨u,v,add,more,le,ge⟩
    have e := Structure.IsCardinalAddition.eq zf pairs add (sum_spec a c)
    have g := Structure.IsCardinalAddition.eq zf pairs more (sum_spec b c)
    subst u v
    exact ⟨le,ge⟩
  exact fun h => ⟨_,_,sum_spec a c,sum_spec b c,h.1,h.2⟩

variable (pr : Profile_d pairs w I f) (a c : Mesh Z hw)

theoremₛ estimate_iff :
    EstimateSum_d pairs E c.val a.val n.val G D f I ↔
      ∀ ei : M.MemberSubset E I,
        Near (total Z pr n ei fe * a) (gridTotal Z p n ei dj fe fd) (size Z hw fe*c) := by
  constructor
  · intro h sub
    obtain_dep ⟨x,y,d,u,v,tx,gy,dc,ux,vd,gap⟩ := h sub
    have ex := total_eq Z pr n sub fe tx
    have ey := grid_total_eq Z p n sub dj fe fd gy
    have sz := size_spec (Z := Z) (hw := hw) fe
    have ed := dc.1.eq_of_equinumerous zf pairs sz.1 (dc.2.trans zf pairs (sz.2.symm zf pairs))
    subst x y d
    have eu := Structure.IsCardinalMultiplication.eq zf pairs ux (mul_spec (total Z pr n sub fe) a)
    have ev := Structure.IsCardinalMultiplication.eq zf pairs vd (mul_spec (size Z hw fe) c)
    subst u v
    exact (gap_iff Z _ _ _).mp gap
  intro h sub
  exact ⟨_,_,_,_,_,total_spec Z pr n sub fe,grid_total_spec Z p n sub dj fe fd,size_spec fe,
    mul_spec _ a,mul_spec _ c,(gap_iff Z _ _ _).mpr (h sub)⟩

theoremₛ grid_estimate
    (one : ∀ i, ∀ hi : M.mem i I, Near (term Z pr n hi * a)
      (total Z (row_profile Z p hi) n dj fd) c) :
    Near (total Z pr n ei fe * a) (gridTotal Z p n ei dj fe fd) (size Z hw fe*c) := by
  let ρ := (((((((Definable.nilEnv w).push I).push f).push D).push G).push n.val).push a.val).push c.val
  let φ : UnarySchema 7 := {code := closedₛ[estimateSum_m_freeClosed] estimateSum_m}
  have read X : φ.denote ρ X ↔ EstimateSum_d pairs X c.val a.val n.val G D f I :=
    readₛ estimateSum_sat_l pairs Z.1 (ρ.push X)
  have spec X (fx : fin X) := (read X).trans (estimate_iff Z p n dj fx fd pr a c)
  suffices h : φ.denote ρ E from (spec E fe).mp h ei
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ E fe
  · intro X empty
    have fx := ZF.finite_empty_l pairs zf hw empty
    apply (spec X fx).mpr
    intro xi
    rw [total_empty Z pr n xi fx empty,grid_empty Z p n xi dj fx fd empty,
      size_empty Z hw fx empty,zero_mul,zero_mul]
    exact Near.refl _
  intro X i Y fx ih ins
  by_cases h : M.mem i X
  · have eq := Z.1.eq_of_same_members Y X fun x =>
      (ins x).trans ⟨fun k => k.elim id (fun e => e.symm ▸ h),Or.inl⟩
    exact eq.symm ▸ ih
  have fy := ZF.finite_insert_l pairs zf hw fx ins
  apply (spec Y fy).mpr
  intro yi
  have xi : M.MemberSubset X I := fun x hx => yi x ((ins x).mpr (.inl hx))
  have hi := yi i ((ins i).mpr (.inr rfl))
  rw [total_insert Z pr n xi yi hi fx fy ins h,grid_insert Z p n xi dj fx fd yi hi fy ins h,
    size_insert Z hw fx fy ins h,add_mul,add_mul,one_mul]
  exact ((spec X fx).mp ih xi).add (one i hi)

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

import SlalomBudget
import CheckedIteration
import PointwiseBounds
import WidthMaps

/-! Ground test spaces and the two-parameter preservation sentence. The function being captured ranges over the entire extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

variable (M : Structure.{u}) in
set_predicate Typed_d / typed_m (w s) in M :=
  ⟪(∀ p ∈ s, ∃ i x, kpair_sat_l(p,i,x)) ∧
    ∀ i x, entry_sat_l(i,x,s) → i ∈ w ∧ x ∈ w⟫

section
variable (I : kpair_convention_l.Interpretation M)

/-- A word of length k over the alphabet m enumerates a superset of the row.
Repetitions are allowed. This also accommodates an empty row. -/
set_predicate Lists_d / lists_m (i s k m t) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(t,k,m) ∧
    ∀ x, entry_sat_l(i,x,s) → ∃ j, entry_sat_l(j,x,t)⟫

set_predicate Fits_d / fits_m (w a h s) in M using I :=
  ⟪typed_sat_l(w,s) ∧ ∀ i k m, entry_sat_l(i,k,h) → entry_sat_l(i,m,a) →
    ∃ t, Lists_d(i,s,k,m,t)⟫

set_predicate Space_d / space_m (w a h W) in M using I :=
  ⟪∀ s, s ∈ W ↔ Fits_d(w,a,h,s)⟫

set_predicate Test_d / test_m (w a W) in M using I :=
  ⟪positive_sat_l(w,a) ∧ ∃ h, budget_sat_l(w,h) ∧ Space_d(w,a,h,W)⟫

/-- The ground set of tests associates each alphabet with all its
spaces of slaloms. After forcing we only quantify over these old pairs. -/
set_predicate Tests_d / tests_m (w X) in M using I :=
  ⟪∀ a W, entry_sat_l(a,W,X) ↔ Test_d(w,a,W)⟫

set_predicate Captured_d / captured_m (w X) in M using I :=
  ⟪∀ a W, entry_sat_l(a,W,X) → ∀ f, Formula.satisfies_isFunctionFromTo_iff(f,w,w) →
    Bounding.lt_sat_l(f,a) → ∃ s ∈ W, f ⊆ s⟫
end

noncomputable def formula : Formula 1 2 := captured_m (.bound 1) .newest

theorem closed : formula.FreeClosed := captured_m_freeClosed _ _ rfl rfl

def Property (N : Structure.{u}) (z : N.Models ZFC) := Captured_d (pairing z)

theorem read (N : Structure.{u}) (z : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η formula ↔ Property N z (η.bound 1) (η.bound 0) :=
  captured_sat_l (pairing z) z.1 η (.bound 1) .newest

theoremₛ typed_sub (prod : M.IsCartesianProduct pairs P w w)
    (ty : Typed_d M w s) : M.MemberSubset s P := by
  intro p hp
  obtain_dep ⟨i,x,ix⟩ := ty.1 p hp
  obtain ⟨hi,hx⟩ := ty.2 i x ⟨p,ix,hp⟩
  exact (prod p).mpr ⟨i,hi,x,hx,ix⟩

theoremₛ space (w a h : M.Domain) : ∃ W, Space_d pairs w a h W := by
  obtainₛ P,prod := ⟪w × w⟫ using pairs
  obtainₛ Q,pow := ⟪𝒫(P)⟫
  obtainₛ W,mem := ⟪s ∈ Q | fits_sat_l(w,a,h,s)⟫ using pairs
  exact ⟨W,fun s => (mem s).trans ⟨And.right,fun fit =>
    ⟨(pow s).mpr (typed_sub Z prod fit.1),fit⟩⟩⟩

theoremₛ tests (w : M.Domain) : ∃ X, Tests_d pairs w X := by
  obtainₛ N,fn := ⟪w ⟶ w⟫ using pairs
  obtainₛ P,prod := ⟪w × w⟫ using pairs
  obtainₛ Q,pow := ⟪𝒫(P)⟫
  obtainₛ Y,all := ⟪𝒫(Q)⟫
  obtainₛ D,dom := ⟪N × Y⟫ using pairs
  obtainₛ X,mem := ⟪p ∈ D | ∃ a W, kpair_sat_l(p,a,W) ∧ test_sat_l(w,a,W)⟫ using pairs
  refine ⟨X,fun a W => ⟨?_,?_⟩⟩
  · rintro ⟨p,aw,hp⟩
    obtain_dep ⟨b,V,bv,h⟩ := ((mem p).mp hp).2
    obtain ⟨rfl,rfl⟩ := pairs.injective aw bv
    exact h
  intro h
  obtain_dep ⟨k,_,sp⟩ := h.2
  have cap : M.mem W Y :=
    (all W).mpr fun s hs => (pow s).mpr (typed_sub Z prod ((sp s).mp hs).1)
  obtain_dep ⟨p,aw⟩ := pairs.total a W
  exact ⟨p,aw,(mem p).mpr ⟨(dom p).mpr ⟨a,(fn a).mpr h.1.1,W,cap,aw⟩,a,W,aw,h⟩⟩

theoremₛ singleton (ff : M.IsSetFunctionFromTo pairs f w w)
    (lt : Bounding.Lt_d M f a) (budget : Positive_d pairs w h) : Fits_d pairs w a h f := by
  refine ⟨⟨ff.1.1,fun _ _ ix => ⟨ff.input_mem_of_pairMember ix,ff.output_mem_of_pairMember ix⟩⟩,?_⟩
  intro i k m ik im
  obtain_dep ⟨x,_,ix⟩ := ff.2.2 i (budget.1.input_mem_of_pairMember ik)
  obtain_dep ⟨j,hj⟩ := budget.2 i k ik
  obtain_dep ⟨t,fn,const⟩ := ZF.exists_constantFunction zf pairs (source := k) (lt i x m ix im)
  exact ⟨t,fn,fun b ib => ⟨j,(const j b).mpr ⟨hj,ff.1.2 i b x ib ix⟩⟩⟩

theoremₛ full (family : Tests_d pairs w X) : Captured_d pairs w X := by
  intro a W h f ff lt
  obtain_dep ⟨k,budget,sp⟩ := ((family a W).mp h).2
  exact ⟨f,(sp f).mpr (singleton Z ff lt budget.1),fun _ h => h⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport

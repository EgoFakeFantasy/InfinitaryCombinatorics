import Formalizations.UniversalNull.NaturalScale

/-! Change coordinates between a comparison table on the given
rational carrier and a set of pairs ((window,n),(m,k)). Both operations
are by separation in the same model. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

section
variable (M : Structure.{u})
set_predicate Posted_d / posted_m (T W n m k) in M :=
  ⟪∃ a b, kpair_sat_l(a,W,n) ∧ kpair_sat_l(b,m,k) ∧ EdgeRel_d(T,a,b)⟫
end

variable {M : Structure.{u}} (Z : M.Models ZFC)

include Z in
theoremₛ post_table (w C D A z o t : M.Domain) :
    ∃ T, ∀ W, M.mem W C → ∀ n, M.mem n w → ∀ m, M.mem m w → ∀ k, M.mem k w →
      (Posted_d M T W n m k ↔ ∃ x, M.mem x D ∧
        Ratio_d M w D A z o x n m k ∧ EdgeRel_d M t W x) := by
  obtainₛ L,l := ⟪C ×ₖ w⟫
  obtainₛ R,r := ⟪w ×ₖ w⟫
  obtainₛ H,h := ⟪L ×ₖ R⟫
  obtainₛ T,e := ⟪p ∈ H | ∃ a b W n m k, kpair_sat_l(p,a,b) ∧ kpair_sat_l(a,W,n) ∧
    kpair_sat_l(b,m,k) ∧ ∃ x ∈ D, ratio_sat_l(w,D,A,z,o,x,n,m,k) ∧ edgeRel_sat_l(t,W,x)⟫
  let J := kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))
  refine ⟨T,fun W s n u m v k d => ?_⟩
  constructor
  · rintro ⟨a,b,c,f,p,y,g⟩
    obtain ⟨_,a',b',W',n',m',k',i,j,q,t'⟩ := (e p).mp y
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ g i
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ c j
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ f q
    exact t'
  intro t'
  obtain ⟨a,c⟩ := J.total W n
  obtain ⟨b,f⟩ := J.total m k
  obtain ⟨p,g⟩ := J.total a b
  have y := (h p).mpr ⟨a,(l a).mpr ⟨W,s,n,u,c⟩,b,(r b).mpr ⟨m,v,k,d,f⟩,g⟩
  exact ⟨a,b,c,f,p,(e p).mpr ⟨y,a,b,W,n,m,k,g,c,f,t'⟩,g⟩

include Z in
theoremₛ collect_table (w C D A z o T : M.Domain) :
    ∃ t, ∀ W, M.mem W C → ∀ x, M.mem x D →
      (EdgeRel_d M t W x ↔ ∃ n, M.mem n w ∧ (∃ j, M.mem j n) ∧ ∃ m, M.mem m w ∧
        ∃ k, M.mem k w ∧ Ratio_d M w D A z o x n m k ∧ Posted_d M T W n m k) := by
  obtainₛ H,h := ⟪C ×ₖ D⟫
  obtainₛ t,e := ⟪p ∈ H | ∃ W x, kpair_sat_l(p,W,x) ∧ ∃ n ∈ w, (∃ j, j ∈ n) ∧
    ∃ m ∈ w, ∃ k ∈ w, ratio_sat_l(w,D,A,z,o,x,n,m,k) ∧ posted_sat_l(T,W,n,m,k)⟫
  refine ⟨t,fun W s x u => ?_⟩
  constructor
  · rintro ⟨p,y,g⟩
    obtain ⟨_,W',x',f,q⟩ := (e p).mp y
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ g f
    exact q
  intro q
  obtain ⟨p,g⟩ := (kpair_interpretation_l M Z.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))).total W x
  exact ⟨p,(e p).mpr ⟨(h p).mpr ⟨W,s,x,u,g⟩,W,x,g,q⟩,g⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

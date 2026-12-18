import DensePull

/-! From simultaneous diagonalization to the non-density definition of 𝔥. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Cone
open YesMetaZFC.SetTheory.Combinatorics

variable {w k P B X Y f g i j n m a b z s t D F H A L E R Q : M.Domain}

section
variable (M : Structure.{u})

/-- A sequence of families each of which contains an infinite
subset of each infinite condition. No openness is required. -/
set_predicate Refines_d / refines_m (w k A) in M :=
  ⟪∀ i ∈ k, ∀ X, infiniteReal_sat_l(w,X) →
    ∃ Y, infiniteReal_sat_l(w,Y) ∧ Y ⊆ X ∧ entry_sat_l(i,Y,A)⟫

set_predicate Diagonal_d / diagonal_m (w k) in M :=
  ⟪∀ A, refines_sat_l(w,k,A) → ∃ X, infiniteReal_sat_l(w,X) ∧
    ∀ i ∈ k, ∃ Y, entry_sat_l(i,Y,A) ∧ ∃ n ∈ w, ∀ m ∈ X, n ∈ m → m ∈ Y⟫

end

/-- Index the pullbacks by k. Unused indices impose no constraint. -/
theoremₛ pullbacks (hw : M.IsOmega w) (seq : Listing pairs w B f)
    (inj : M.IsSetInjectionFromTo pairs g F k)
    (dense : ∀ D, M.mem D F → Sp_dense_d pairs w D) :
    ∃ A, Refines_d M w k A ∧
      ∀ D i Y, M.mem D F → Entry_d M D i g → Entry_d M i Y A → Pull_d M f D Y := by
  obtainₛ P,power := ⟪𝒫(w)⟫
  obtainₛ L,prod := ⟪k × P⟫ using pairs
  obtainₛ A,mem := ⟪z ∈ L | ∃ i X, kpair_sat_l(z,i,X) ∧
    ∀ D ∈ F, entry_sat_l(D,i,g) → pull_sat_l(f,D,X)⟫
  have add i (hi : M.mem i k) Y (inf : InfiniteReal_d M w Y)
      (ok : ∀ D, M.mem D F → Entry_d M D i g → Pull_d M f D Y) : Entry_d M i Y A := by
    obtain_dep ⟨z,key⟩ := (pairs).total i Y
    exact ⟨z,key,(mem z).mpr ⟨(prod z).mpr ⟨i,hi,Y,(power Y).mpr inf.1,key⟩,i,Y,key,ok⟩⟩
  refine ⟨A,?_,?_⟩
  · intro i hi X inf
    by_cases use : ∃ D, M.mem D F ∧ Entry_d M D i g
    · obtain_dep ⟨D,hd,di⟩ := use
      obtain_dep ⟨Y,big,sub,hit⟩ := pull_dense Z hw seq (dense D hd) inf
      exact ⟨Y,big,sub,add i hi Y big (fun E _ ei => inj.2 D E i di ei ▸ hit)⟩
    exact ⟨X,inf,fun _ h => h,add i hi X inf (fun D hd di => (use ⟨D,hd,di⟩).elim)⟩
  rintro D i Y hd di ⟨z,key,ha⟩
  obtain_dep ⟨_,j,X,key',law⟩ := (mem z).mp ha
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
  exact law D hd di

/-- The intersection is dense below *each* infinite condition. -/
theoremₛ no_miss (hw : M.IsOmega w) (meet : Diagonal_d M w k)
    (cap : M.CardinalLessOrEqual pairs F k) : ¬ Miss_d pairs w F := by
  rintro ⟨dense,B,inf,no⟩
  obtain_dep ⟨f,seq⟩ := listing Z hw inf
  obtain_dep ⟨g,inj⟩ := cap
  obtain_dep ⟨A,ok,back⟩ := pullbacks Z hw seq inj dense
  obtain_dep ⟨X,big,all⟩ := meet A ok
  obtain_dep ⟨Y,sub,large,image⟩ := infinite_image Z hw seq big
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  apply no
  refine ⟨Y,large,(fe_subset_tail_l pairs zf hw large.1).mpr ⟨o,ho,fun y h _ => sub y h⟩,?_⟩
  intro D hd
  obtain_dep ⟨i,hi,di⟩ := inj.1.2.2 D hd
  obtain_dep ⟨L,hit,past⟩ := all i hi
  exact lift_meet Z hw seq (dense D hd) large image past (back D i L hd di hit)

end Characteristics.Cone
end InfinitaryCombinatorics.CountableSupport

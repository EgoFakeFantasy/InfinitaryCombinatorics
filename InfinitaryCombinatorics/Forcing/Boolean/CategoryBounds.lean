import InfinitaryCombinatorics.Forcing.Boolean.DifferenceCategory
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteDense
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteFour
import CategorySimultaneous

/-! Simultaneous splitting and reaping in the internal Baire space. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration

variable {M : Structure.{1}} (Z : M.Models ZFC) {w k c P F : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z hw

open BaireCategory InternalRelation
variable {S N s t r n v : M.Domain}

def simultaneous {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
    (w : M.Domain) : InternalRelation M :=
  ⟨InfiniteRows_d I w,fun X => M.MemberSubset X w,CutsRows_d I w⟩

theoremₛ simultaneous_min (space : Space_d pairs w S N) (hn : Non_d pairs w S N n) :
    ∃ t, OmegaSplitAt_d pairs w t := by
  obtain_dep ⟨A,size,split⟩ := omega_split_of_non Z hw space hn
  let ρ := (Definable.nilEnv w).push w
  let φ : UnarySchema 1 := { code := closedₛ .neg (belowOmegaSplit_m (.bound 1) .newest) }
  have read i : φ.denote ρ i ↔ (simultaneous pairs w).Upper pairs i := by
    have r : φ.denote ρ i ↔ ¬ BelowOmegaSplit_d pairs w i :=
      not_congr (readₛ belowOmegaSplit_sat_l pairs Z.1 (ρ.push i) (.bound 1) .newest)
    exact r.trans ((below_iff (S := simultaneous pairs w)).not.trans not_not)
  exact exists_minimum Z φ ρ read hn.1.1 ⟨A,size,split.1,fun _ rows => omega_upper Z hw split rows⟩

theoremₛ split_le_simultaneous (sn : SplitAt_d pairs w s) (tn : OmegaSplitAt_d pairs w t) :
    s = t ∨ M.mem s t := by
  rcases KP.ordinal_trichotomy_l kp sn.1.1 tn.1.1 with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  obtain_dep ⟨A,cap,sub,hit⟩ := tn.2.1
  exfalso
  apply sn.2.2 t gt A cap
  refine ⟨sub,fun Y _ large => ?_⟩
  obtain_dep ⟨x,rows,use⟩ := constant_rows Z hw large
  obtain_dep ⟨a,ha,cut⟩ := hit x rows
  exact ⟨a,ha,use a cut⟩

theoremₛ simultaneous_le_non (space : Space_d pairs w S N)
    (tn : OmegaSplitAt_d pairs w t) (hn : Non_d pairs w S N n) : t = n ∨ M.mem t n := by
  obtain_dep ⟨A,size,split⟩ := omega_split_of_non Z hw space hn
  have num : (simultaneous pairs w).Minimum pairs t := tn
  exact num.le Z hn.1.1 ⟨A,size,split.1,fun _ rows => omega_upper Z hw split rows⟩

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate ReapSize_d / reapSize_m (w a) in M using I :=
  ⟪∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,a) ∧ reapingFamily_sat_l(w,A)⟫

/-- All infinite subsets of ω form a reaping family. A proposed splitter
of ω is itself infinite, so it fails on its own row. -/
theoremₛ reaping_min (power : M.IsPowerSetOf P w) : ∃ r, ReapingAt_d pairs w r := by
  obtainₛ A,mem := ⟪X ∈ P | infiniteReal_sat_l(w,X)⟫
  have good : ReapingFamily M w A := by
    refine ⟨fun X hx => ((mem X).mp hx).2,fun X sub => ?_⟩
    apply Classical.byContradiction
    intro all
    have splits Y (inf : InfiniteReal_d M w Y) : Split_d M w Y X :=
      Classical.byContradiction fun no => all ⟨Y,(mem Y).mpr ⟨(power Y).mpr inf.1,inf⟩,no⟩
    have inf : InfiniteReal_d M w w :=
      ⟨fun _ h => h,(large_iff Z hw (fun _ h => h)).mp (fun i hi => ⟨i,hi,KP.mem_irrefl_d kp i,hi⟩)⟩
    have big : InfiniteReal_d M w X := by
      refine ⟨sub,fun i hi => ?_⟩
      obtain_dep ⟨j,_,ij,hj⟩ := (splits w inf i hi).1
      exact ⟨j,hj,ij⟩
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    obtain_dep ⟨j,hj,_,no⟩ := (splits X big o ho).2
    exact no hj
  let ρ := (Definable.nilEnv w).push w
  let φ : UnarySchema 1 := { code := closedₛ reapSize_m (.bound 1) .newest }
  have read i : φ.denote ρ i ↔ ReapSize_d pairs w i :=
    readₛ reapSize_sat_l pairs Z.1 (ρ.push i) (.bound 1) .newest
  obtain_dep ⟨a,card⟩ := ZFC.cardinal_rep_l pairs Z A
  obtain_dep ⟨f,hf⟩ := card.2.symm zf pairs
  obtain_dep ⟨r,rn⟩ := Characteristics.least_size Z (W := ReapingFamily M w) φ ρ read
    card.1.1 ⟨A,⟨f,hf.1⟩,good⟩
  exact ⟨r,reaping_at Z hw rn⟩

theoremₛ cov_le_reaping (space : Space_d pairs w S N)
    (cv : Cov_d pairs w S N v) (rn : ReapingAt_d pairs w r) : v = r ∨ M.mem v r := by
  obtain_dep ⟨A,size,good⟩ := rn.2.1
  exact cov_le_reap Z hw space cv rn.1.1 ⟨A,size,(reaping_iff Z hw A).mp good⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean

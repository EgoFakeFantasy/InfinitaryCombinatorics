import Formalizations.UniversalNull.SlotCount
import Formalizations.UniversalNull.DiagonalTruth
import DiagramSlots

/-! At row n, avoid every value forced below the given cone by
a condition occurring with relative frequency at least 1/n.
At n = 0 the frequency requirement itself is impossible. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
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
open Birth Guardrail.Prediction
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs

variable (M : Structure.{u}) in
set_predicate Accepted_d / accepted_m (D V b s n i p) in M :=
  ⟪∃ x y, check_sat_l(b,n,x) ∧ check_sat_l(b,i,y) ∧ rel_force_sat_l(D,V,D,s,p,x,y)⟫

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Heavy_d / heavy_m (p i n s b t D V L F) bound in M using I₀ :=
  ⟪entry_sat_l(p,t,V) ∧ frequent_sat_l(L,F,n,p) ∧ accepted_sat_l(D,V,b,s,n,i,p)⟫
set_predicate Avoid_d / avoid_m (i n s b t D V L F) bound in M using I₀ :=
  ⟪∀ p ∈ D, entry_sat_l(p,t,V) → frequent_sat_l(L,F,n,p) → ¬ accepted_sat_l(D,V,b,s,n,i,p)⟫
end

def SlotLimit (I₀ : kpair_convention_l.Interpretation M) (w D V b s t : M.Domain) :=
  ∀ n, M.mem n w → ∀ q, M.mem q D → ∀ X, M.MemberSubset X w → Finite_d I₀ w X →
    (∀ i, M.mem i X → ∃ p, M.mem p D ∧ ent p t V ∧ ent q p V ∧ Accepted_d M D V b s n i p) →
      M.CardinalLessOrEqual I₀ X n

theoremₛ thin_value (hw : M.IsOmega w) (ord : Cond_order_d M D V D)
    (panel : DirectedPanel_d M D V J F) (tr : Trials_d pairs w J I L)
    (cap : SlotLimit pairs w D V b s t) (hn : M.mem n w) :
    ∃ i, M.mem i w ∧ Avoid_d pairs i n s b t D V L F := by
  let ρ := ((((((((Definable.nilEnv w).push F).push L).push V).push D).push t).push b).push s).push n
  let φ : BinarySchema 8 := {code := closedₛ[heavy_m_freeClosed] heavy_m}
  have read i p : φ.denote ρ i p ↔ Heavy_d pairs p i n s b t D V L F :=
    readₛ heavy_sat_l pairs Z.1 ((ρ.push i).push p)
  apply Classical.byContradiction
  intro no
  obtainₛ C,nn := ⟪n × n⟫ using pairs
  have finN : fin n := ⟨n,hn,CantorMass.refl Z n⟩
  have fc := ZF.finite_product_l pairs zf hw finN finN nn
  have le : card w C := by
    refine finite_test Z hw fc ?_
    intro B bw fb
    obtain_dep ⟨f,ff,choice⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := B) (Y := D) (by
      intro i hi
      apply Classical.byContradiction
      intro neg
      exact no ⟨i,bw i hi,fun p hp pt fr hit => neg ⟨p,hp,(read i p).mpr ⟨pt,fr,hit⟩⟩⟩)
    have req i p (ip : ent i p f) := (read i p).mp (choice i p ip)
    refine sample_bound Z hw ord panel tr fb ff (fun i p ip => (req i p ip).2.1) nn ?_
    intro q hq X xb common
    refine cap n hn q hq X (fun i hi => bw i (xb i hi)) (ZF.finite_subset_l pairs zf fb xb) ?_
    intro i hi
    obtain_dep ⟨p,hp,ip⟩ := ff.2.2 i (xb i hi)
    exact ⟨p,hp,(req i p ip).1,common i hi p ip,(req i p ip).2.2⟩
  obtain_dep ⟨k,hk,ck⟩ := fc
  obtain_dep ⟨m,suc,hm⟩ := hw.1.2 k hk
  exact ZF.finite_ordinal_not_le_l pairs zf hw m hm k suc.predecessor_mem
    (CantorMass.trans Z (inc Z ((hw.isOrdinal kp).transitive.memberSubset hm))
      (CantorMass.trans Z le ck))

theoremₛ avoid_heavy (hw : M.IsOmega w) (ord : Cond_order_d M D V D)
    (panel : DirectedPanel_d M D V J F) (tr : Trials_d pairs w J I L)
    (cap : SlotLimit pairs w D V b s t) :
    ∃ g, fn g w w ∧ ∀ n i, ent n i g → Avoid_d pairs i n s b t D V L F := by
  let ρ := (((((((Definable.nilEnv w).push F).push L).push V).push D).push t).push b).push s
  let φ : BinarySchema 7 := {code := closedₛ[avoid_m_freeClosed] avoid_m}
  have read n i : φ.denote ρ n i ↔ Avoid_d pairs i n s b t D V L F :=
    readₛ avoid_sat_l pairs Z.1 ((ρ.push n).push i)
  obtain_dep ⟨g,ff,choice⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro n hn
    obtain_dep ⟨i,hi,a⟩ := thin_value Z hw ord panel tr cap hn
    exact ⟨i,hi,(read n i).mpr a⟩)
  exact ⟨g,ff,fun n i ni => (read n i).mp (choice n i ni)⟩

theoremₛ reduce_rate (sub : M.MemberSubset m n) (fr : Frequent_d pairs L F m p) :
    Frequent_d pairs L F n p := by
  obtain_dep ⟨U,hu,ok⟩ := fr
  refine ⟨U,hu,?_⟩
  intro B hb X cut
  obtain_dep ⟨C,mx,le⟩ := ok B hb X cut
  obtainₛ E,nx := ⟪n × X⟫ using pairs
  exact ⟨E,nx,CantorMass.trans Z le
    (product Z mx nx (inc Z sub) (CantorMass.refl Z X))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

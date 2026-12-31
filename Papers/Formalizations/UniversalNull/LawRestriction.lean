import Formalizations.UniversalNull.ReadBorelLaw
import Formalizations.UniversalNull.ModelProbabilities
import Formalizations.UniversalNull.NaturalScale

/-! The recovered probability has an internal clopen comparison
table. Testing every mesh lower endpoint is enough to compare a
unit real with a rational, including equality at a boundary. -/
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

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

section
variable (M : Structure.{u})
set_predicate DigitOrder_d / digitOrder_m (w D L A z o n k q) in M :=
  ⟪∀ u ∈ D, ∀ v ∈ D, Repeated_d(w,D,A,z,n,q,u) → Repeated_d(w,D,A,z,k,o,v) →
    ¬ EdgeRel_d(L,u,v)⟫
set_predicate PriceOrder_d / priceOrder_m (w D L A z o a q) in M :=
  ⟪∀ n k, entry_sat_l(n,k,a) → DigitOrder_d(w,D,L,A,z,o,n,k,q)⟫
end

theoremₛ restrict_law {M : Structure.{u}} (Z : M.Models ZFC)
    (w C D L A z o ν : M.Domain) :
    ∃ t, ∀ W, M.mem W C → ∀ q, M.mem q D →
      (EdgeRel_d M t W q ↔ ∃ a, Entry_d M W a ν ∧ PriceOrder_d M w D L A z o a q) := by
  let J := kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))
  obtainₛ T,g := ⟪C ×ₖ D⟫
  obtainₛ t,k := ⟪p ∈ T | ∃ W q, kpair_sat_l(p,W,q) ∧ ∃ a, entry_sat_l(W,a,ν) ∧
    priceOrder_sat_l(w,D,L,A,z,o,a,q)⟫
  refine ⟨t,fun W m q h => ?_⟩
  constructor
  · rintro ⟨p,v,e⟩
    obtain ⟨_,W',q',e',a⟩ := (k p).mp v
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M e e'
    exact a
  intro a
  obtain ⟨p,e⟩ := J.total W q
  exact ⟨p,(k p).mpr ⟨(g p).mpr ⟨W,m,q,h,e⟩,W,q,e,a⟩,e⟩

variable {V : StandardWorld.{u}} (r : Ruler V)

theorem Ruler.digit_order (n k : ℕ) (q : ℚ) :
    DigitOrder_d V.model V.w r.D r.L r.A r.z r.o (V.nat n) (V.nat k) (r.num q) ↔
      (k:ℝ) ≤ n * (q:ℝ) := by
  have g : EdgeRel_d V.model r.L (n • r.rat q).val (k • r.unit).val ↔ n * q < (k:ℚ) := by
    rw [← r.rat_mul_nat,← r.rat_nat]
    exact r.num_lt _ _
  constructor
  · intro h
    have a : (k:ℚ) ≤ n*q := le_of_not_gt (fun l => h _ (n • r.rat q).mem _
      (k • r.unit).mem (r.repeated_at n (r.rat q)) (r.repeated_at k r.unit) (g.mpr l))
    exact_mod_cast a
  intro m i a j b u v
  have p := r.repeated_value n (r.rat q) ⟨i,a⟩ u
  have t := r.repeated_value k r.unit ⟨j,b⟩ v
  have l : (k:ℚ) ≤ n*q := by exact_mod_cast m
  rw [show i = _ from congrArg Ruler.Entry.val p,show j = _ from congrArg Ruler.Entry.val t,g]
  exact not_lt.mpr l

theorem Ruler.price_order {a} (h : V.unitCode a) (q : ℚ) :
    PriceOrder_d V.model V.w r.D r.L r.A r.z r.o a (r.num q) ↔ h.value ≤ (q:ℝ) := by
  constructor
  · intro k
    apply remove_mesh_error (c := 1)
    intro n
    have m := (r.digit_order n _ _).mp (k _ _ (h.entry n))
    exact (h.enclosure n).2.trans (add_le_add m le_rfl)
  intro l i j m
  obtain ⟨n,rfl,rfl⟩ := h.read_entry m
  exact (r.digit_order _ _ _).mpr
    ((h.enclosure n).1.trans (mul_le_mul_of_nonneg_left l (by positivity)))

variable {L : V.model.Domain} (l : LawReading V L)

theorem LawReading.coded {μ : Measure Bits}
    (p : ∀ W : Window, μ.real (W : Set Bits) = l.value (V.win W)) :
    r.codedMeasure μ := by
  obtain ⟨t,f⟩ := restrict_law V.zfc V.w V.C r.D r.L r.A r.z r.o L
  refine ⟨t,funext fun W => funext fun q => propext ?_⟩
  change EdgeRel_d V.model t _ _ ↔ μ.real (W : Set Bits) ≤ (q:ℝ)
  rw [p,f _ (V.win_mem _) _ (r.num_mem q)]
  constructor
  · rintro ⟨a,k,m⟩
    obtain ⟨h,d⟩ := l.read _ _ k
    rw [← d]
    exact (r.price_order h _).mp m
  intro u
  obtain ⟨a,k⟩ := l.law.1 _ (V.borel_window W)
  obtain ⟨h,d⟩ := l.read _ _ k
  exact ⟨a,k,(r.price_order h _).mpr (d.trans_le u)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

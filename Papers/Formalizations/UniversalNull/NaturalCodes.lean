import Formalizations.UniversalNull.NaturalTables
import Formalizations.UniversalNull.ModelProbabilities

/-! A canonical coding of Borel measures by clopens and natural
numbers alone. The definition uses neither the rational carrier nor its
order, addition or sequence of budgets. -/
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

variable (U : StandardWorld.{u})

def StandardWorld.hasMeasure (μ : Measure Bits) : Prop :=
  ∃ T, ∀ W : Window, ∀ n m k : ℕ, 0 < n → ∀ q : ℚ, n * q + m = k →
    (Posted_d U.model T (U.win W) (U.nat n) (U.nat m) (U.nat k) ↔
      (μ (W : Set Bits)).toReal ≤ (q : ℝ))

def StandardWorld.nullForAll (X : Set Bits) : Prop :=
  ∀ μ : Measure Bits, IsProbabilityMeasure μ → NoAtoms μ → U.hasMeasure μ → U.outer μ X = 0

variable {U} (r : Ruler U)

theorem Ruler.coded_iff (μ : Measure Bits) : r.codedMeasure μ ↔ U.hasMeasure μ := by
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨T,p⟩ := post_table U.zfc U.w U.C r.D r.A r.z r.o t
    refine ⟨T,fun W n m k hn q f => ?_⟩
    rw [p _ (U.win_mem W) _ (U.check_mem n) _ (U.check_mem m) _ (U.check_mem k)]
    have a : EdgeRel_d U.model t (U.win W) (r.num q) ↔
        (μ (W : Set Bits)).toReal ≤ (q : ℝ) := by
      change r.cuts t W q ↔ lawCuts μ W q
      rw [e]
    refine ⟨?_,fun h => ⟨_,r.num_mem q,(r.ratio_iff _ _ _ _).mpr f,a.mpr h⟩⟩
    rintro ⟨x,j,l,b⟩
    obtain ⟨v,rfl⟩ := r.num_all j
    have g := (r.ratio_iff v n m k).mp l
    have c : v = q := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') (add_right_cancel (g.trans f.symm))
    subst v
    exact a.mp b
  rintro ⟨T,p⟩
  obtain ⟨t,e⟩ := collect_table U.zfc U.w U.C r.D r.A r.z r.o T
  refine ⟨t,?_⟩
  funext W q
  apply propext
  refine (e _ (U.win_mem W) _ (r.num_mem q)).trans ?_
  constructor
  · rintro ⟨n,hn,b,m,hm,k,hk,l,h⟩
    obtain ⟨n,rfl⟩ := U.ordinary_nat hn
    obtain ⟨m,rfl⟩ := U.ordinary_nat hm
    obtain ⟨k,rfl⟩ := U.ordinary_nat hk
    have a : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact U.empty_check _ b.choose_spec)
    exact (p W n m k a q ((r.ratio_iff q n m k).mp l)).mp h
  intro h
  obtain ⟨n,m,k,a,g⟩ := r.ratio_exists q
  exact ⟨_,U.check_mem n,⟨_,U.lt_check a⟩,_,U.check_mem m,_,U.check_mem k,
    (r.ratio_iff _ _ _ _).mpr g,(p W n m k a q g).mpr h⟩

theorem Ruler.coded_invariant (s : Ruler U) (μ : Measure Bits) :
    r.codedMeasure μ ↔ s.codedMeasure μ :=
  (r.coded_iff μ).trans (s.coded_iff μ).symm

theorem Ruler.universal_eq : r.universal = U.nullForAll := by
  funext X
  apply propext
  unfold Ruler.universal StandardWorld.nullForAll
  simp only [r.coded_iff]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

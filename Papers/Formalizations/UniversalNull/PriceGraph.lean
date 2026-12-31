import Formalizations.UniversalNull.PriceDigits
import Formalizations.UniversalNull.AllProbabilities
import Formalizations.UniversalNull.ReadRealSum

/-! Uniformize the price code over the entire internal Borel family.
This produces an actual set in the model. Its domain contains every
internal Borel set, including sets without an old code. -/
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

variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "pairs" => kpair_interpretation_l M (And.left Z)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))

theoremₛ price_function {w P C E D L A z o t X : M.Domain}
    (total : ∀ n, M.mem n w → ∃ k, M.mem k w ∧ PriceDigit_d M w P C E D L A z o t X n k)
    (uniq : ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ l, M.mem l w →
      PriceDigit_d M w P C E D L A z o t X n k →
      PriceDigit_d M w P C E D L A z o t X n l → k = l) :
    ∃ R, M.IsSetFunctionFromTo pairs R w w ∧ PriceCode_d M w P C E D L A z o t X R := by
  obtainₛ R,f,h := ⟪n ∈ w ↦ k ∈ w | k ∈ w ∧ priceDigit_sat_l(w,P,C,E,D,L,A,z,o,t,X,n,k)⟫ using pairs
  case unique => exact fun n m k l a b => uniq n m k a.1 l b.1 a.2 b.2
  exact ⟨R,f,fun n k m => ((h n k).mp m).2.2⟩

theoremₛ price_relation {w P C E D L A z o t : M.Domain}
    (g : ∀ X, ∃ R, M.IsSetFunctionFromTo pairs R w w ∧
      PriceCode_d M w P C E D L A z o t X R) :
    ∃ ν, (∀ X, Borel_d pairs w P X → ∃ R, Entry_d M X R ν) ∧
      (∀ X R U, Entry_d M X R ν → Entry_d M X U ν → R = U) ∧
      ∀ X R, Entry_d M X R ν → Borel_d pairs w P X ∧
        M.IsSetFunctionFromTo pairs R w w ∧ PriceCode_d M w P C E D L A z o t X R := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ B,b := ⟪X ∈ Q | borel_sat_l(w,P,X)⟫ using pairs
  obtainₛ T,space := ⟪w ⟶ w⟫ using pairs
  let ρ := ((((((((((Definable.nilEnv w).push w).push P).push C).push E).push D).push L).push A).push z).push o).push t
  let φ : BinarySchema 10 := {
    code := closedₛ priceCode_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X R : φ.denote ρ X R ↔ PriceCode_d M w P C E D L A z o t X R :=
    readₛ priceCode_sat_l M Z.1 ((ρ.push X).push R) (.bound 11) (.bound 10)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨ν,fn,ch⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := B) (Y := T) (by
    intro X _
    obtain_dep ⟨R,h,d⟩ := g X
    exact ⟨R,(space _).mpr h,(rel X R).mpr d⟩)
  refine ⟨ν,?_,fn.1.2,?_⟩
  · intro X k
    obtain_dep ⟨R,_,m⟩ := fn.2.2 _ ((b X).mpr ⟨(pq _).mpr k.1,k⟩)
    exact ⟨R,m⟩
  intro X R m
  exact ⟨((b _).mp (fn.input_mem_of_pairMember m)).2,
    (space _).mp (fn.output_mem_of_pairMember m),(rel X R).mp (ch X R m)⟩

variable {V : StandardWorld.{u}} {μ : Measure Bits} [IsProbabilityMeasure μ] (r : Ruler V)

theorem Ruler.price_function_exists {t} (e : r.cuts t = lawCuts μ) (X) :
    ∃ R, V.model.IsSetFunctionFromTo V.pairing R V.w V.w ∧
      PriceCode_d V.model V.w V.P V.C V.E r.D r.L r.A r.z r.o t X R := by
  apply price_function V.zfc
  · intro n h
    obtain ⟨n,rfl⟩ := V.ordinary_nat h
    exact ⟨_,V.check_mem _,(r.price_digit e _ _ _).mpr rfl⟩
  intro n a k b l c d f
  obtain ⟨n,rfl⟩ := V.ordinary_nat a
  obtain ⟨k,rfl⟩ := V.ordinary_nat b
  obtain ⟨l,rfl⟩ := V.ordinary_nat c
  exact congrArg V.nat (((r.price_digit e _ _ _).mp d).symm.trans ((r.price_digit e _ _ _).mp f))

theorem Ruler.price_function_read {t X R} (e : r.cuts t = lawCuts μ)
    (f : V.model.IsSetFunctionFromTo V.pairing R V.w V.w)
    (h : PriceCode_d V.model V.w V.P V.C V.E r.D r.L r.A r.z r.o t X R) :
    ∃ k : V.unitCode R, k.value = V.price μ X := by
  apply StandardWorld.floor_unit (V.cost_bounds μ (V.traceBits X)) f
  intro n i m
  exact (Nat.floor_eq_iff (mul_nonneg (by positivity) (V.cost_bounds μ _).1)).mp
    ((r.price_digit e X n i).mp (h _ _ m))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

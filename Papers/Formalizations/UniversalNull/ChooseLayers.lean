import Formalizations.UniversalNull.NaturalCodes
import Formalizations.UniversalNull.ModelAdditivity
import YesMetaZFC.SetTheory.DependentChoice

/-! Select an entire sequence of clopen families inside the model.
Removing irrelevant entries from each family bounds the range of
the choice function by the internal power set of the clopens. -/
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

theoremₛ choose_layers {w P C E D d t X : M.Domain} (e : M.mem E C)
    (h : Outer_d M w P C E D d t X) :
    ∃ F Q, M.IsSetFunctionFromTo pairs F w Q ∧
      ∀ j S, M.PairMember pairs j S F → Layer_d M P C E D d t X j S := by
  obtainₛ Q,pq := ⟪𝒫(C)⟫
  let ρ := (((((((Definable.nilEnv w).push P).push C).push E).push D).push d).push t).push X
  let φ : BinarySchema 7 := {
    code := closedₛ layer_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j S : φ.denote ρ j S ↔ Layer_d M P C E D d t X j S :=
    readₛ layer_sat_l M Z.1 ((ρ.push j).push S) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := Q) (by
    intro j a
    obtain_dep ⟨S,b,c,l,g⟩ := h.2 j a
    obtainₛ T,m := ⟪W ∈ C | W ∈ S⟫
    refine ⟨T,(pq _).mpr (fun W k => ((m W).mp k).1),(rel _ _).mpr
      ⟨(m E).mpr ⟨e,b⟩,?_,?_,?_⟩⟩
    · intro U u V v W y z i k
      exact (m W).mpr ⟨y,c U u V v W y z ((m _).mp i).2 ((m _).mp k).2⟩
    · exact fun W y k => l W y ((m _).mp k).2
    intro x p q
    obtain_dep ⟨W,r,s,y⟩ := g x p q
    exact ⟨W,r,(m W).mpr ⟨r,s⟩,y⟩)
  exact ⟨F,Q,fn,fun j S k => (rel j S).mp (pick j S k)⟩

variable (V : StandardWorld.{u})

def StandardWorld.codedRows (S : ℕ → V.model.Domain) :=
  ∃ F Q, V.model.IsSetFunctionFromTo V.pairing F V.w Q ∧
    ∀ n, V.model.PairMember V.pairing (V.nat n) (S n) F

def StandardWorld.codedGdelta (H : Set Bits) :=
  ∃ S, V.codedRows S ∧ H = ⋂ n, V.openRow (S n)

variable {V} (r : Ruler V)

include r in
theorem Ruler.choose_open_rows {μ : Measure Bits} [IsFiniteMeasure μ]
    (m : V.hasMeasure μ) {X} (s : V.model.MemberSubset X V.P)
    (h : V.outer μ (V.traceBits X) = 0) :
    ∃ S, V.codedRows S ∧ ∀ j,
      V.traceBits X ⊆ V.openRow (S j) ∧ μ (V.openRow (S j)) ≤ budget j := by
  obtain ⟨t,e⟩ := (r.coded_iff μ).mpr m
  obtain ⟨F,Q,f,a⟩ := choose_layers V.zfc V.windows.2.2.2.1 ((r.outer_iff e X).mpr ⟨s,h⟩)
  choose S _ k using fun j => f.2.2 _ (V.check_mem j)
  exact ⟨S,⟨F,Q,f,k⟩,fun j => ((r.open_layer e X _ j).mp (a _ _ (k j))).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

import Formalizations.UniversalNull.PriceApproximation
import CantorUnion

/-! Internal choice gives approximations whose entire union has one
open code. A late injection reserves distinct summable budgets. -/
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

theoremₛ approximate_selection {w P C E D L A d t J I : M.Domain}
    (inj : M.IsSetInjectionFromTo pairs J I w)
    (h : ∀ X, M.mem X I → ∀ j, M.mem j w → ∃ S, M.MemberSubset S C ∧
      ApproxRow_d M P C E D L A d t X j S) :
    ∃ F Q R, M.IsSetFunctionFromTo pairs F I Q ∧
      (∀ X S, Entry_d M X S F → ApproxPick_d M P C E D L A d t J X S) ∧
      ∀ W, M.mem W R ↔ ∃ X S, Entry_d M X S F ∧ M.mem W S := by
  obtainₛ Q,pq := ⟪𝒫(C)⟫
  let ρ := (((((((((Definable.nilEnv w).push P).push C).push E).push D).push L).push A).push d).push t).push J
  let φ : BinarySchema 9 := {
    code := closedₛ approxPick_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X S : φ.denote ρ X S ↔ ApproxPick_d M P C E D L A d t J X S :=
    readₛ approxPick_sat_l M Z.1 ((ρ.push X).push S) (.bound 10) (.bound 9) (.bound 8)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := I) (Y := Q) (by
    intro X m
    obtain_dep ⟨j,n,e⟩ := inj.1.2.2 X m
    obtain_dep ⟨S,s,k⟩ := h X m j n
    exact ⟨S,(pq _).mpr s,(rel X S).mpr ⟨j,e,k⟩⟩)
  obtainₛ B,b := ⟪ranₛ(F)⟫
  obtainₛ R,a := ⟪⋃B⟫
  refine ⟨F,Q,R,fn,fun X S z => (rel X S).mp (pick X S z),fun W => (a W).trans ?_⟩
  constructor
  · rintro ⟨S,m,k⟩
    obtain_dep ⟨X,z⟩ := (b _).mp m
    exact ⟨X,S,z,k⟩
  rintro ⟨X,S,z,k⟩
  exact ⟨S,(b _).mpr ⟨X,z⟩,k⟩

variable {V : StandardWorld.{u}} {μ : Measure Bits} [IsProbabilityMeasure μ] (r : Ruler V)

include r in
theorem Ruler.selected_opens (m : V.hasMeasure μ) {I} (size : V.atMost I V.w) (k : ℕ) :
    ∃ (O : V.elements I → Set Bits) (j : V.elements I → ℕ), Function.Injective j ∧
      (∀ i, k+1 ≤ j i) ∧ V.codedOpen (⋃ i, O i) ∧
      ∀ i, V.codedOpen (O i) ∧ V.traceBits i.val ⊆ O i ∧
        μ.real (O i) ≤ V.price μ i.val + (precision (j i) : ℝ) := by
  obtain ⟨t,e⟩ := (r.coded_iff μ).mpr m
  obtain ⟨J,inj,late⟩ := CantorMass.tail_index V.zfc V.windows.1 (V.check_mem (k+1)) size
  obtain ⟨F,Q,R,f,h,z⟩ := approximate_selection V.zfc (P := V.P) (C := V.C)
    (E := V.E) (D := r.D) (L := r.L) (A := r.A) (d := r.d) (t := t) inj (by
      intro X _ i a
      obtain ⟨n,rfl⟩ := V.ordinary_nat a
      exact r.approx_exists e X n)
  choose S _ g using fun i : V.elements I => f.2.2 _ i.property
  have each (i : V.elements I) : ∃ j, Entry_d V.model i.val (V.nat j) J ∧
      ApproxRow_d V.model V.P V.C V.E r.D r.L r.A r.d t i.val (V.nat j) (S i) := by
    obtain ⟨n,a,b⟩ := h _ _ (g i)
    obtain ⟨j,rfl⟩ := V.ordinary_nat (inj.1.output_mem_of_pairMember a)
    exact ⟨j,a,b⟩
  choose j l b using each
  refine ⟨fun i => V.openRow (S i),j,?_,?_,?_,?_⟩
  · intro i a eq
    exact Subtype.ext (inj.2 _ _ _ (l i) (eq.symm ▸ l a))
  · exact fun i => le_of_not_gt fun t => late _ _ (l i) (V.lt_check t)
  · refine (V.codedOpen_iff _).mpr ⟨R,Set.ext fun x => ?_⟩
    rw [V.open_mem,mem_iUnion]
    constructor
    · rintro ⟨W,u,p⟩
      obtain ⟨X,T,a,c⟩ := (z _).mp u
      let i : V.elements I := ⟨X,f.input_mem_of_pairMember a⟩
      have eq : T = S i := f.1.2 _ _ _ a (g i)
      exact ⟨i,(V.open_mem _ _).mpr ⟨W,by rw [← eq]; exact c,p⟩⟩
    rintro ⟨i,u⟩
    obtain ⟨W,d,p⟩ := (V.open_mem _ _).mp u
    exact ⟨W,(z _).mpr ⟨_,_,g i,d⟩,p⟩
  exact fun i => ⟨V.code_row _,((r.approx_row e _ _ _).mp (b i)).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

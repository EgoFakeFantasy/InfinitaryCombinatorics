import MadIdealRows
import YesMetaZFC.SetTheory.Combinatorics.BlockWidth

/-! Native dyadic sums as actual finite cardinal sums, using the
power set of an internal finite ordinal as the denominator. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate DyadicToken_d / dyadicToken_m (f n p) in M :=
  ⟪∃ i ∈ n, ∃ r a B q, entry_sat_l(i,r,f) ∧ a ∈ r ∧ B ⊆ n ∧
    (∀ j ∈ B, i ∈ j) ∧ kpair_sat_l(q,a,B) ∧ kpair_sat_l(p,i,q)⟫

variable (M : Structure.{u}) in
set_predicate DyadicMassCode_d / dyadicMassCode_m (f n X) in M :=
  ⟪∀ p, p ∈ X ↔ dyadicToken_sat_l(f,n,p)⟫

/- The literal partial numerator has one token for each i<n, each
a<f(i), and each subset of the n-i-1 subsequent positions. Its
cardinality is 2^n times the partial sum of f(i)/2^(i+1).
This definition uses only actual internal finite sets, not external
natural arithmetic or a named real-valued sum. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicBudget_d / dyadicBudget_m (w f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,w,w) ∧ ∃ K ∈ w,
    ∀ n ∈ w, ∃ X P H, dyadicMassCode_sat_l(f,n,X) ∧
      Formula.satisfies_isPowerSet_iff(P,n) ∧
      Formula.satisfies_isCartesianProduct_iff(H,K,P) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(X,H)⟫

variable {w f n : M.Domain}

theoremₛ dyadic_mass_exists (hw : M.IsOmega w)
    (fn : M.IsSetFunctionFromTo pairs f w w) (_hn : M.mem n w) :
    ∃ X, DyadicMassCode_d M f n X := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf n
  obtain_dep ⟨R,prod⟩ := ZF.exists_cartesianProduct zf pairs w P
  obtain_dep ⟨L,prodL⟩ := ZF.exists_cartesianProduct zf pairs n R
  obtainₛ X,law := ⟪p ∈ L | dyadicToken_sat_l(f,n,p)⟫
  refine ⟨X,fun p => ⟨fun hp => ((law p).mp hp).2,fun ht => (law p).mpr ⟨?_,ht⟩⟩⟩
  obtain_dep ⟨i,hi,r,a,B,q,ir,ar,bn,_,aq,iq⟩ := ht
  have aw := (hw.isOrdinal kp).transitive r (fn.output_mem_of_pairMember ir) a ar
  have qR : M.mem q R := (prod q).mpr ⟨a,aw,B,(pow B).mpr bn,aq⟩
  exact (prodL p).mpr ⟨i,hi,q,qR,iq⟩

/-- Zero charges give the exact zero bounded budget, with all
denominator powersets and products constructed in the model. -/
theoremₛ dyadic_zero_budget (_hw : M.IsOmega w)
    {o : M.Domain} (empty : ∀ a, ¬ M.mem a o) (ho : M.mem o w)
    (fn : M.IsSetFunctionFromTo pairs f w w)
    (zero : ∀ i r, Entry_d M i r f → r = o) : DyadicBudget_d pairs w f := by
  refine ⟨fn,o,ho,?_⟩
  intro n hn
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf n
  obtain_dep ⟨H,prod⟩ := ZF.exists_cartesianProduct zf pairs o P
  have code : DyadicMassCode_d M f n o := by
    intro p
    constructor
    · intro hp
      exact (empty p hp).elim
    · intro ht
      obtain_dep ⟨i,hi,r,a,B,q,ir,ar,_,_,_,_⟩ := ht
      exact (empty a (zero i r ir ▸ ar)).elim
  exact ⟨o,P,H,code,pow,prod,ZF.exists_inclusionInjection zf pairs
    (fun p hp => (empty p hp).elim)⟩

theoremₛ zero_rank_sequence (hw : M.IsOmega w)
    {o : M.Domain} (empty : ∀ a, ¬ M.mem a o) (ho : M.mem o w) :
    ∃ f, DyadicBudget_d pairs w f ∧ ∀ i r, Entry_d M i r f → r = o := by
  let φ : BinarySchema 1 := { code := closedₛ Formula.extensionalEq .newest (.bound 2) }
  let ρ := (Definable.nilEnv o).push o
  have read i r : φ.denote ρ i r ↔ r = o := by
    simp only [φ,schema_eval,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w)
    (fun i hi => ⟨o,ho,(read i o).mpr rfl⟩)
  have hz : ∀ i r, Entry_d M i r f → r = o := fun i r ir => (read i r).mp (law i r ir)
  exact ⟨f,dyadic_zero_budget Z hw empty ho fn hz,hz⟩

end Formalizations.MeetingMADNegativeInner
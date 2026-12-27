import TraceReflection
import Formalizations.MeetingMADNegativeGlobal.NativeIndexedDensity

/-! Simultaneous closure on a stationary set of stages in the final extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)



open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Pmax.Prep YesMetaZFC.SetTheory.InnerModel

variable {ω κ : M.Domain}

/-- The closure proof underlying the original stationary reflection
actually gives a club of closed points, not merely a stationary witness. -/

theorem reflecting_schema_club (hw : M.IsOmega ω) (hωκ : M.mem ω κ)
    (reg : M.IsRegularCardinal pairs κ) {n} (ψ : BinarySchema n) (ρ : Env M n)
    (P : M.Domain → M.Domain → Prop)
    (rel : ∀ i j, ψ.denote ρ i j ↔ P i j)
    (next : ∀ i, M.mem i κ → ∃ j, M.mem j κ ∧ P i j) :
    ∃ C, Oc_club_d κ C ∧ ∀ a, M.mem a C → ∀ i, M.mem i a →
        ∃ j, M.mem j a ∧ P i j := by
  obtain_dep ⟨g, fn, law⟩ := ZFC.uniformize_formula_l pairs Z ψ ρ (X := κ) (Y := κ) (by
    intro i hi
    obtain_dep ⟨j,hj,h⟩ := next i hi
    exact ⟨j,hj,(rel i j).mpr h⟩)
  obtain_dep ⟨C,club,closed⟩ := oc_fn_club_l pairs zf hw hωκ reg (fn0_of_function_l kp fn)
  refine ⟨C,club,fun a ca i hi => ?_⟩
  have ha := club.1.1 a ca
  obtain_dep ⟨j,_,ij⟩ := fn.2.2 i (reg.1.1.transitive a ha i hi)
  exact ⟨j,((closed a).mp ca).2.2 i j hi ij,(rel i j).mp (law i j ij)⟩


namespace EnumTrace

variable {n : Nat} (ψ : BinarySchema n) (ρ : Env M n)
variable (hE : Extensional M) in
set_predicate Witness_d / witness_m (ρ:assign[n] H X i) in M using hE, ψ :=
  ⟪∃ Y, entry_sat_l(i,Y,H) ∧ binary_pred_sat_l(ρ, X,Y)⟫

variable (hE : Extensional M) in
set_predicate Batch_d / batch_m (ρ:assign[n] P w F C G H a d) in M using hE, ψ :=
  ⟪∀ X ∈ P, atStage_sat_l(w,F,C,G,X,a) →
    ∃ i ∈ d, witness_sat_l(ρ,H,X,i)⟫

variable {w c γ P F C G H a Y : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs

/-- Every layer has a simultaneous strict bound for its requested
enumeration witnesses. The chosen bound is computed internally. -/
theorem batch_bound (reg : M.IsRegularCardinal pairs γ)
    (inf : M.IsInfiniteCardinal pairs w c) (lt : M.mem c γ)
    (layer : Layer_d M P w F C G a Y) (small : card Y c)
    (response : ∀ X, M.mem X P → ∃ i, M.mem i γ ∧ ∃ Z, Entry_d M i Z H ∧ ψ.denote ρ X Z) :
    ∃ d, M.mem d γ ∧ Batch_d ψ ρ P w F C G H a d := by
  let σ : Env M (n+1) := ρ.push H
  let θ : BinarySchema (n+1) := {
    code := closedₛ witness_m ψ (fun i => .bound ⟨i.val+3, by omega⟩)
      (.bound 2) (.bound 1) .newest }
  have rel X i : θ.denote σ X i ↔ Witness_d ψ ρ H X i := by
    simp only [θ, schema_eval, witness_sat_l ψ Z.1]
    rfl
  obtain_dep ⟨g,fn,law⟩ := ZFC.uniformize_formula_l pairs Z θ σ (X := Y) (Y := γ) (by
    intro X hx
    obtain_dep ⟨i,hi,Z,ent,ok⟩ := response X ((layer X).mp hx).1
    exact ⟨i,hi,(rel X i).mpr ⟨Z,ent,ok⟩⟩)
  obtain_dep ⟨D,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have sub : M.MemberSubset D γ := fun i hi => ((ran i).mp hi).elim fun _ h =>
    fn.output_mem_of_pairMember h
  obtain_dep ⟨d,hd,cut⟩ := regular_cut Z reg lt sub (small_range Z inf.1.1 small fn.1 fn.2.1 ran)
  refine ⟨d,hd,?_⟩
  intro X hx code
  obtain_dep ⟨i,hi,xi⟩ := fn.2.2 X ((layer X).mpr ⟨hx,code⟩)
  exact ⟨i,cut i ((ran i).mpr ⟨X,xi⟩),(rel X i).mp (law X i xi)⟩

/-- If all earlier real layers are small, there is a club on which every
earlier layer has its specified enumeration witnesses within the same
ordinal prefix. Works in the final model, independent of diamond. -/
theorem reflection_club (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w c)
    (reg : M.IsRegularCardinal pairs γ) (wc : M.mem w c) (lt : M.mem c γ)
    (small : ∀ a, M.mem a γ → ∃ Y, Layer_d M P w F C G a Y ∧ card Y c)
    (response : ∀ X, M.mem X P → ∃ i, M.mem i γ ∧ ∃ Z, Entry_d M i Z H ∧ ψ.denote ρ X Z) :
    ∃ E, Oc_club_d γ E ∧ ∀ a, M.mem a E → ∀ X, M.mem X P →
      (∃ b, M.mem b a ∧ AtStage_d M w F C G X b) →
      ∃ i, M.mem i a ∧ ∃ Z, Entry_d M i Z H ∧ ψ.denote ρ X Z := by
  let σ : Env M (n+6) := (((((ρ.push P).push w).push F).push C).push G).push H
  let θ : BinarySchema (n+6) := {
    code := closedₛ batch_m ψ (fun i => .bound ⟨i.val+8, by omega⟩)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i j : θ.denote σ i j ↔ Batch_d ψ ρ P w F C G H i j := by
    simp only [θ,schema_eval,batch_sat_l ψ Z.1]
    rfl
  obtain_dep ⟨E,club,close⟩ := reflecting_schema_club Z hw
    (reg.1.1.transitive c lt w wc) reg θ σ _ rel (by
      intro a ha
      obtain_dep ⟨Y,layer,cap⟩ := small a ha
      exact batch_bound Z ψ ρ reg inf lt layer cap response)
  refine ⟨E,club,?_⟩
  rintro a ca X hx ⟨b,hb,read⟩
  obtain_dep ⟨d,hd,ok⟩ := close a ca b hb
  obtain_dep ⟨i,hi,Y,ent,respond⟩ := ok X hx read
  exact ⟨i,(reg.1.1.mem (club.1.1 a ca)).transitive d hd i hi,Y,ent,respond⟩

#print axioms reflecting_schema_club
#print axioms batch_bound
#print axioms reflection_club
end EnumTrace
end InfinitaryCombinatorics.CountableSupport

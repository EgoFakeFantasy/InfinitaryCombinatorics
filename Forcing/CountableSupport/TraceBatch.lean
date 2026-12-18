import TraceAnswers

/-! Closing one prefix under positive decisions and relational witnesses. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RowTrace

variable {ω w κ γ b δ α β F K D V L B R C G P A i j x y Y X H T q a p c k r E S n W J U I : M.Domain}

variable (M : Structure.{u}) in
set_predicate Batch_d / batch_m (w κ F C G T A Q P I J α β) in M :=
  ⟪∀ i ∈ κ, ∀ X ∈ P, atStage_sat_l(w,F,I,J,X,α) →
    answer_sat_l(w,F,C,G,T,A,Q,i,X,β)⟫

/-- The demands of one layer have at most κ many indices and
at most κ many reals. Bound their answering stages internally. -/
theorem batch_bound (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w κ)
    (reg : M.IsRegularCardinal pairs γ) (lt : M.mem κ γ)
    (power : M.IsPowerSetOf P w) (layer : Layer_d M P w F I J α Y)
    (cap : M.CardinalLessOrEqual pairs Y κ)
    (approx : Approximates M w κ γ F C G T A) (Q : M.Domain) :
    ∃ β, M.mem β γ ∧ Batch_d M w κ F C G T A Q P I J α β := by
  obtainₛ L,prod := ⟪κ × Y⟫ using pairs
  have refl : M.CardinalLessOrEqual pairs κ κ := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have size := ZF.infinite_product_l pairs zf hw inf refl cap prod
  let ρ := (((((((Definable.nilEnv w).push w).push F).push C).push G).push T).push A).push Q
  let φ : BinarySchema 7 := {
    code := closedₛ request_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel z β : φ.denote ρ z β ↔ Request_d M w F C G T A Q z β :=
    readₛ request_sat_l M Z.1 ((ρ.push z).push β)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,choices⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := L) (Y := γ) (by
    intro z hz
    obtain_dep ⟨i,hi,X,hx,key⟩ := (prod z).mp hz
    have sub := (power X).mp ((layer X).mp hx).1
    obtain_dep ⟨β,hβ,ans⟩ := answer_at Z reg.isLimitOrdinal approx hi sub Q
    exact ⟨β,hβ,(rel z β).mpr ⟨i,X,key,ans⟩⟩)
  obtain_dep ⟨S,range⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have sg : M.MemberSubset S γ := fun d hd =>
    ((range d).mp hd).elim fun _ h => fn.output_mem_of_pairMember h
  obtain_dep ⟨β,hβ,cut⟩ := regular_cut Z reg lt sg (small_range Z inf.1.1 size fn.1 fn.2.1 range)
  refine ⟨β,hβ,?_⟩
  intro i hi X hx code
  obtain_dep ⟨z,key⟩ := (pairs).total i X
  obtain_dep ⟨a,_,za⟩ := fn.2.2 z ((prod z).mpr ⟨i,hi,X,(layer X).mpr ⟨hx,code⟩,key⟩)
  obtain_dep ⟨i',X',key',ok⟩ := (rel z a).mp (choices z a za)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
  exact answer_later approx (cut a ((range a).mpr ⟨z,za⟩)) hβ ok

end RowTrace
end InfinitaryCombinatorics.CountableSupport

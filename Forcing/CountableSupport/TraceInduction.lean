import TraceCompose

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TraceStage_d / traceStage_m (F T b N W γ) in M using I :=
  ⟪γ ∈ N → ∀ α B R D V, α ∈ N → α ⊆ γ →
    entry_sat_l(α, B, F) → entry_sat_l(α, R, T) → entry_sat_l(γ, D, F) → entry_sat_l(γ, V, T) →
      traceInterval_sat_l(α, B, R, b, D, V, N, W)⟫

variable {ω χ I κ H N W δ F T b γ D V : M.Domain}

def AdjacentTrace (F T b N W γ : M.Domain) : Prop :=
  ∀ α B R β C S, M.mem α N → M.mem β N → M.MemberSubset β γ → M.SuccessorOf β α →
    Entry_d M α B F → Entry_d M α R T → Entry_d M β C F → Entry_d M β S T →
      TraceInterval_d pairs α B R b C S N W

/-- Propagate the trace property at adjacent steps through all
internal intervals up to γ. The outer hull need not be the hull
used for the ordinary proper iteration lemma. -/
theorem trace_induction {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (outer : Hsub_d pairs ω κ H W)
    (sub : M.MemberSubset N W) (nw : M.mem N W)
    (fn : M.mem F N) (tn : M.mem T N) (wn : M.mem ω N)
    (rule : Row_rule_d pairs true ω φ ρ) (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (closed : RefinesIn M D V N) (next : AdjacentTrace Z F T b N W γ) :
    TraceStage_d pairs F T b N W γ := by
  let η := (((((Definable.nilEnv b).push F).push T).push b).push N).push W
  let ψ : UnarySchema 5 := {
    code := closedₛ traceStage_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i : ψ.denote η i ↔ TraceStage_d pairs F T b N W i :=
    readₛ traceStage_sat_l pairs Z.1 (η.push i) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have sys := it.1
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  apply (law γ).mp
  apply ord.inductionWithin (ψ.denote η)
  · obtain_dep ⟨C, sep⟩ := ZF.separation_exists_d zf ψ.neg η γ
    exact ⟨C, fun i => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using sep i⟩
  intro i io le ih
  have ig : M.MemberSubset i γ := le.elim (fun eq => eq ▸ fun _ h => h) ord.transitive.memberSubset
  apply (law i).mpr
  intro ni α B R C S an ai hb hr hc hs
  have ad := (sys.conditions.2.2 α).mpr ⟨B, hb⟩
  have id' := (sys.conditions.2.2 i).mpr ⟨C, hc⟩
  rcases sys.conditions.1.wellOrder.linear.compare α ad i id' with eq | lt | gt
  · have same := Z.1.eq_of_same_members α i eq
    subst α
    have bc := sys.conditions.2.1.2 i B C hb hc
    have rs := sys.relations.2.1.2 i R S hr hs
    subst B R
    exact trace_id Z (sys.stages i C S hc hs)
  · rcases io.classify Z.1 with zero | ⟨j, jo, succ⟩ | lim
    · exact (zero α lt).elim
    · obtain_dep ⟨hw, _, _, hh, _, _, _, _, _, model, inc, elem⟩ := id hull
      have jn := selem_predecessor_l pairs model.2 (ZF.h_transitive_l pairs zf hh) zf hw inc elem ni jo succ
      have aj : M.MemberSubset α j := by
        rcases (succ α).mp lt with h | eq
        · exact jo.transitive.memberSubset h
        exact fun x hx => (eq x).mp hx
      have ji := succ.predecessor_mem
      obtain_dep ⟨P, L, hp, hl⟩ := prefix_rows Z sys hc ji
      exact trace_comp Z hull jn aj (sys.stages α B R hb hr) (sys.stages j P L hp hl).order
        (sys.links α j B R P L hb hr hp hl aj)
        (sys.links j i P L C S hp hl hc hs (io.transitive.memberSubset ji))
        ((law j).mp (ih j ji) jn α B R P L an aj hb hr hp hl)
        (next j P L i C S jn ni ig succ hp hl hc hs)
    exact trace_limit Z enum onto hull outer sub nw fn tn wn rule it lim ni hc hs
      (refine_prefix Z (sys.links i γ C S D V hc hs hd hv ig) closed)
      (fun a P L j U Y na nj ji aj => (law j).mp (ih j ji) nj a P L U Y na aj)
      an lt hb hr
  exact (KP.mem_irrefl_d kp i (ai i gt)).elim
end RowQuotient

end InfinitaryCombinatorics.CountableSupport

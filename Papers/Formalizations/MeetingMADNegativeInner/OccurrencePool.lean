import Formalizations.MeetingMADNegativeInner.CanonicalDense
import ReflectRow

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal InfinitaryCombinatorics.CountableSupport
open scoped YesMetaZFC.Tactic.Slim

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) (K : M.Models KP) in
set_predicate OccSlot_d / occSlot_m (w F H β ξ p) in M using I, K :=
  ⟪∃ B R enum, entry_sat_l(β,B,F) ∧ entry_sat_l(β,R,H) ∧
    CanonDense_d(w,B,R,enum) ∧ ξ ∈ w ∧ Formula.satisfies_orderedPairMem_iff(ξ,p,enum)⟫

variable (I : kpair_convention_l.Interpretation M) (K : M.Models KP) in
set_predicate Occurs_d / occurs_m (w F H p β) in M using I, K :=
  ⟪∃ ξ ∈ w, OccSlot_d(w,F,H,β,ξ,p)⟫

variable (I : kpair_convention_l.Interpretation M) (K : M.Models KP) in
set_predicate OccPool_d / occPool_m (w F H γ p) in M using I, K :=
  ⟪∃ β ∈ γ, Occurs_d(w,F,H,p,β)⟫

variable (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- The occurrence test is a fixed binary schema, suitable for the actual
coefficient-book reflection lemma. -/
def occurrenceSchema : BinarySchema 3 :=
  {code := closedₛ occurs_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}

def occurrenceEnv (w F H : M.Domain) : Env M 3 :=
  ⟨fun i => [H,F,w].get i,fun _ => w⟩

theorem occurrenceSchema_read (w F H p β : M.Domain) :
    occurrenceSchema.denote (occurrenceEnv w F H) p β ↔ Occurs_d I w F H p β := by
  simp only [occurrenceSchema,schema_read,occurs_sat_l I K Z.1]
  rfl

/-- The union of all earlier canonical dense dictionaries is a genuine
internal dense set of the final order. Its membership and earlier occurrence
test are actual object formulas, not external catalog selections. -/
theorem occurrencePool_dense (vl : M.SatisfiesSentence Axioms.vl_axiom)
    {om w γ δ F H D V b : M.Domain}
    (sys : Row_system_d I δ F H b)
    (supp : Row_system_supp_d I true om F)
    (reg : M.IsRegularCardinal I γ) (wk : M.mem om γ)
    (den : PrefixDensity I γ F H w)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V H) :
    ∃ E, Dense_set_d M D V D E ∧
      (∀ p, M.mem p E ↔ M.mem p D ∧ OccPool_d I w F H γ p) ∧
      ∀ p, M.mem p E → ∃ β, M.mem β γ ∧
        occurrenceSchema.denote (occurrenceEnv w F H) p β := by
  let φ : UnarySchema 4 := {code := closedₛ occPool_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η : Env M 4 := ⟨fun i => [γ,H,F,w].get i,fun _ => w⟩
  have read p : φ.denote η p ↔ OccPool_d I w F H γ p := by
    simp only [φ,schema_read,occPool_sat_l I K Z.1]
    rfl
  obtain ⟨E,hE⟩ := ZF.separation_exists_d Z φ η D
  have book p := (hE p).trans (and_congr_right fun _ => read p)
  have dense : Dense_set_d M D V D E := by
    refine ⟨fun p hp => ⟨((book p).mp hp).1,?_⟩,fun p hp _ => ?_⟩
    · intro eq
      exact KP.mem_irrefl_d K D (eq ▸ ((book p).mp hp).1)
    · obtain ⟨β,B,hβ,hB,pB⟩ := row_early C sys supp reg.isCardinal.1 hd hv
        (fun _ => regular_cut C reg wk) hp
      obtain ⟨B',R,hB',hR⟩ := prefix_rows C sys hd hβ
      have eq := sys.conditions.2.1.2 β B B' hB hB'
      subst B'
      have link := sys.links β γ B R D V hB hR hd hv (reg.isCardinal.1.transitive.memberSubset hβ)
      obtain ⟨f,hf⟩ := canonDense_of_basis C vl ⟨p,pB⟩ (den β B R hβ hB hR)
      obtain ⟨i,hi,q,iq,hq⟩ := hf.1.2 p pB
      have pD := link.mem p pB
      have qD := link.mem q hq.1
      have qE := (book q).mpr ⟨qD,β,hβ,i,hi,B,R,f,hB,hR,hf,hi,iq⟩
      have qp := (link.order q p hq.1 pB).mpr hq.2.2
      exact ⟨q,⟨qD,fun eq => KP.mem_irrefl_d K D (eq ▸ qD),qp⟩,qE⟩
  refine ⟨E,dense,book,fun p hp => ?_⟩
  obtain ⟨β,hβ,occ⟩ := ((book p).mp hp).2
  exact ⟨β,hβ,(occurrenceSchema_read C w F H p β).mpr occ⟩

/-- A literal history restriction preserves every slot test below its cut.
No dense enumeration can change because its own stage B,R are unchanged. -/
theorem occSlot_history_iff {w F H F' H' α β ξ p : M.Domain}
    (hβ : M.mem β α)
    (cutF : ∀ i, M.mem i α → ∀ B, Entry_d M i B F' ↔ Entry_d M i B F)
    (cutH : ∀ i, M.mem i α → ∀ R, Entry_d M i R H' ↔ Entry_d M i R H) :
    OccSlot_d I w F' H' β ξ p ↔ OccSlot_d I w F H β ξ p := by
  constructor
  · rintro ⟨B,R,f,hB,hR,hf,hξ,hp⟩
    exact ⟨B,R,f,(cutF β hβ B).mp hB,(cutH β hβ R).mp hR,hf,hξ,hp⟩
  · rintro ⟨B,R,f,hB,hR,hf,hξ,hp⟩
    exact ⟨B,R,f,(cutF β hβ B).mpr hB,(cutH β hβ R).mpr hR,hf,hξ,hp⟩

#print axioms occurrencePool_dense
#print axioms occSlot_history_iff

end

end Formalizations.MeetingMADNegativeInner

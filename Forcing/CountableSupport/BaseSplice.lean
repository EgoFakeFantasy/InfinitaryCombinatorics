import QuotientStep
import HullContext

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

variable (M : Structure.{u}) in
set_predicate SpliceCode_d / spliceCode_m (t r) in M :=
  ⟪∀ α u q, triple_sat_l(t, α, u, q) → row_splice_sat_l(α, u, q, r)⟫

variable {ω χ I N γ D V H K X q α B R b β C S u r : M.Domain}

def SpliceClosed (M : Structure.{u}) (γ D N : M.Domain) : Prop :=
  ∀ β u q, M.mem β γ → M.mem β N → M.mem u D → M.mem u N → M.mem q D → M.mem q N →
    ∃ r, M.mem r N ∧ Row_splice_d M β u q r

theorem splice_seed (hw : M.IsOmega ω) (γ D : M.Domain) :
    ∃ f, ∀ χ I N, Hsub_d pairs ω χ I N → M.mem f N → SpliceClosed M γ D N := by
  obtain_dep ⟨a, code⟩ := KP.exists_pair kp γ D
  obtain_dep ⟨κ, P, reg, lt, hh, ap⟩ := ZFC.h_cover_l pairs Z hw a
  have tr := ZF.h_transitive_l pairs zf hh
  have dp := tr a ap D ((code D).mpr (.inr rfl))
  have gp := tr a ap γ ((code γ).mpr (.inl rfl))
  have closed : PairClosed M P := fun _ _ _ hx hy xy => ZFC.h_kpair_l Z hw reg lt hh xy hx hy
  let φ : BinarySchema 0 := { code := closedₛ spliceCode_m (.bound 1) .newest }
  let η := Definable.nilEnv D
  have law t r : φ.denote η t r ↔ SpliceCode_d M t r :=
    readₛ spliceCode_sat_l M Z.1 ((η.push t).push r) (.bound 1) .newest
  obtain_dep ⟨f, sel⟩ := select_class Z φ η _ law P (by
    intro t _
    by_cases ex : ∃ β u q, Triple_d M t β u q
    · obtain_dep ⟨β, u, q, h⟩ := ex
      obtain_dep ⟨r, hr⟩ := row_splice_exists_l M zf β u q
      refine ⟨r, fun i v s h' => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj_l M h h'
      exact hr
    exact ⟨t, fun i v s h => (ex ⟨i, v, s, h⟩).elim⟩)
  refine ⟨f, fun χ I N hull fn β u q bg bn ud un qd qn => ?_⟩
  obtain_dep ⟨t, ht, ct⟩ := inside_triple Z hull closed
    (show Inside M P N β from ⟨tr γ gp β bg, bn⟩)
    (show Inside M P N u from ⟨tr D dp u ud, un⟩)
    (show Inside M P N q from ⟨tr D dp q qd, qn⟩)
  obtain_dep ⟨r, rn, hr⟩ := Selects.lookup Z sel hull fn ht.2 ht.1
  exact ⟨r, rn, hr β u q ct⟩

/-- A request possible below q remains possible below q with its
prefix replaced by any stronger condition of the same generic. -/
theorem possible_splice (last : Row_link_d pairs β C S D V)
    (bits : Bits M ω D V H K) {G} (gen : Generic_d M C S C G)
    (hq : M.mem q D) (gu : G u) (splice : Row_splice_d M β u q r)
    {a} (rest : M.IsRestrictionOf pairs a q β) (ua : Entry_d M u a S)
    (can : Possible M ω C D V H q X G) : Possible M ω C D V H r X G := by
  intro n hn
  obtain_dep ⟨s, active, sq, hit⟩ := can n hn
  obtain_dep ⟨v, vc, vs⟩ := last.restrict s active.1
  have gv := (active_iff Z last gen active.1 vc vs).mp active
  obtain_dep ⟨t, gt, tv, tu⟩ := gen.directed v u gv gu
  have tc := (gen.proper t gt).1
  obtain_dep ⟨w, sw⟩ := row_splice_exists_l M zf β t s
  obtain ⟨wd, ws, wt⟩ := last.splice s v t w active.1 vs tc tv sw
  have uc := (gen.proper u gu).1
  have wu := bits.trans w t u wd (last.mem t tc) (last.mem u uc) wt ((last.order t u tc uc).mpr tu)
  have wr := last.splice_glb q a u r w hq rest uc ua splice wd
    (bits.trans w s q wd active.1 hq ws sq) wu
  have tw : M.IsRestrictionOf pairs t w β :=
    ⟨(last.rows t tc).graph, row_splice_prefix_l (last.rows t tc) sw⟩
  exact ⟨w, (active_iff Z last gen wd tc tw).mpr gt, wr,
    fun i hi ix => (bits.down s w active.1 wd ws i).1 (hit i hi ix)⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport

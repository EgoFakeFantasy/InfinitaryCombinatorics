import SplitRequests
import TraceSeed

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
set_predicate OrIncompatible_d / orIncompatible_m (ω D H V p X J i r) in M :=
  ⟪¬ cmp_sat_l(D, V, D, r, p) ∨ splitTask_sat_l(ω, H, V, p, X, J, i, r)⟫

variable {ω D H V p X J N : M.Domain}

theorem trace_split_graph (O : Cond_order_d M D V D) (closed : RefinesIn M D V N)
    (dn : M.mem D N) (pd : M.mem p D) (pn : M.mem p N)
    (opts : ∀ q, M.mem q D → M.mem q N → Entry_d M q p V → ∀ i,
      ∃ r, M.mem r D ∧ M.mem r N ∧ Entry_d M r q V ∧ SplitTask_d M ω H V p X J i r) :
    ∃ E L, M.IsSetFunctionFromTo pairs E ω L ∧ ∀ i Y, Entry_d M i Y E →
      TraceDense_d M D V N Y ∧ ∀ r, M.mem r Y → OrIncompatible_d M ω D H V p X J i r := by
  let η := (((((((Definable.nilEnv ω).push ω).push D).push H).push V).push p).push X).push J
  let φ : BinarySchema 7 := {
    code := closedₛ orIncompatible_m (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i r : φ.denote η i r ↔ OrIncompatible_d M ω D H V p X J i r :=
    readₛ orIncompatible_sat_l M Z.1 ((η.push i).push r) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E, L, seq, graph⟩ := request_graph Z φ η ω D _ law
  refine ⟨E, L, seq, fun i Y iy => ⟨?_, fun r hr => ((graph i Y iy r).mp hr).2⟩⟩
  intro q qd qn
  by_cases cmp : Cmp_d M D V D q p
  · obtain_dep ⟨v, vq, vp⟩ := cmp
    obtain_dep ⟨s, sn, sd, sq, sp⟩ := closed D q p (fun _ h => h) dn qd qn pd pn ⟨v, vq.1, vq.2.2, vp⟩
    obtain_dep ⟨r, rd, rn, rs, task⟩ := opts s sd sn sp i
    exact ⟨r, rd, rn, (graph i Y iy r).mpr ⟨rd, .inr task⟩, O.trans r s q rd sd qd rs sq⟩
  exact ⟨q, qd, qn, (graph i Y iy q).mpr ⟨qd, .inl cmp⟩, O.refl q qd⟩

variable {χ I W E L m : M.Domain}

theorem trace_split_hits (outer : Hsub_d pairs ω χ I W)
    (seq : M.IsSetFunctionFromTo pairs E ω L) (ew : M.mem E W) (wn : M.mem ω W)
    (req : ∀ i Y, Entry_d M i Y E → TraceDense_d M D V N Y ∧
      ∀ r, M.mem r Y → OrIncompatible_d M ω D H V p X J i r)
    (master : TraceMaster_d M D V N W m)
    {U} (gen : Generic_d M D V D U) (gm : U m) (gp : U p) :
    ∀ i, M.mem i ω → ∃ r, U r ∧ SplitTask_d M ω H V p X J i r := by
  intro i hi
  obtain_dep ⟨Y, _, iy⟩ := seq.2.2 i hi
  have yw := hull_lookup Z outer seq.1 ew (hull_nat Z outer wn i hi) iy
  obtain_dep ⟨r, _, ry, gr⟩ := trace_generic Z gen gm master yw (req i Y iy).1
  obtain_dep ⟨s, gs, sr, sp⟩ := gen.directed r p gr gp
  exact ⟨r, gr, ((req i Y iy).2 r ry).resolve_left
    (fun no => no ⟨s, ⟨(gen.proper s gs).1, (gen.proper s gs).2, sr⟩, sp⟩)⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport

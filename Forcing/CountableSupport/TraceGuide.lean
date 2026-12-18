import TraceState
import MillerTasks

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal Miller

variable {ω χ I N A T S P w : M.Domain}

variable (M : Structure.{u}) in
set_predicate ConeIn_d / coneIn_m (A P w Q) in M :=
  ⟪Q ∈ A ∧ narrow_sat_l(P, w, Q)⟫

/-- Reflect a cone in any tree presentation. The bounded condition
uses only the partial order of initial segments. -/
theorem reflect_cone (hull : Hsub_d pairs ω χ I N)
    (an : M.mem A N) (pn : M.mem P N) (wn' : M.mem w N)
    (existsCone : ∃ Q, ConeIn_d M A P w Q) :
    ∃ Q, M.mem Q N ∧ ConeIn_d M A P w Q := by
  obtain_dep ⟨hw, _, _, hh, _, _, J, _, K, model, sub, elem⟩ := hull
  have tr := ZF.h_transitive_l pairs zf hh
  let L := smdl_structure_l pairs (R := J) sub.source.2.1
  let B := smdl_structure_l pairs (R := K) sub.target.2.1
  let a : Fin 3 → M.Domain := Fin.cases w (Fin.cases P (fun _ => A))
  have ha : ∀ i, M.mem (a i) N := Fin.cases wn' (Fin.cases pn (fun _ => an))
  let ρ : Env L 3 := ⟨fun i => ⟨a i, sub.subset _ (ha i)⟩, fun _ => ⟨A, sub.subset _ an⟩⟩
  let η : Env B 3 := ⟨fun i => ⟨a i, ha i⟩, fun _ => ⟨A, an⟩⟩
  let φ : UnarySchema 3 := { code := closedₛ coneIn_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have law (Q : L.Domain) : φ.denote ρ Q ↔ ConeIn_d M A P w Q.val := by
    apply (UnarySchema.read_open _ _ ρ Q).trans
    apply (coneIn_sat_l L _ (.bound 3) (.bound 2) (.bound 1) .newest).trans
    let c : L.Domain := ⟨A, sub.subset _ an⟩
    let p : L.Domain := ⟨P, sub.subset _ pn⟩
    let t : L.Domain := ⟨w, sub.subset _ wn'⟩
    have mem := smem_member_l pairs sub.source model.2
    have inc := smem_subset_l pairs sub.source model.2 tr
    change ConeIn_d L c p t Q ↔ _
    apply and_congr (mem Q c) (and_congr (inc Q p) ?_)
    constructor
    · intro h x hx
      let y : L.Domain := ⟨x, tr _ Q.property x hx⟩
      exact (or_congr (inc y t) (inc t y)).mp (h y ((mem y Q).mpr hx))
    intro h y hy
    exact (or_congr (inc y t) (inc t y)).mpr (h _ ((mem y Q).mp hy))
  obtain_dep ⟨Q, hq, narrow⟩ := existsCone
  obtain_dep ⟨Y, hy⟩ := selem_witness_l pairs zf hw sub elem φ ρ η (fun _ => rfl)
    ⟨⟨Q, tr A (sub.subset A an) Q hq⟩, (law _).mpr ⟨hq, narrow⟩⟩
  exact ⟨Y.val, Y.property, (law _).mp hy⟩

/-- In the first extension only cone witnesses, not the entire schedule,
need to belong to the lifted elementary submodel. -/
theorem trace_cone (hull : Hsub_d pairs ω χ I N) (wn : M.mem ω N)
    (an : M.mem A N) (pos : Poset_d pairs ω A T S)
    (hp : M.mem P A) (pn : M.mem P N) (wp : M.mem w P) :
    ∃ Q, M.mem Q N ∧ ConeIn_d M A P w Q := by
  have ⟨hw, reg, lt, hh, _, _, _, _, _, model, sub, elem⟩ := hull
  obtain_dep ⟨g, hg⟩ := ZF.countable_fseq_l pairs zf hw
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) pos.1
  obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection zf pairs ((pos.2.1 P).mp hp).1.1
  have wn' := selem_countable_subset_l pairs model.2 Z hw reg lt hh sub elem wn pn
    (ZF.exists_compositionInjection zf pairs hf hg) w wp
  exact reflect_cone Z hull an pn wn' (cone Z hw pos hp wp)

end RowQuotient

end InfinitaryCombinatorics.CountableSupport

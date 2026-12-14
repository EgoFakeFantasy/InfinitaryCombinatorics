import SuccessorOver
import MillerUnbounded
import ValueSentences
import YesMetaZFC.Model.Forcing.Truth.Isomorphism

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω X b α β B R D V δ F K : M.Domain} {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "earlier" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U

/-- The checked family itself must suffice against all functions of this row. -/
def UnboundedAt (ω X b D V : M.Domain) (U : M.Domain → Prop) : Prop :=
  ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
    (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
    UnboundedFamily (pairing ez) (e ω) (e X)

namespace Miller

/-- Preservation across an arbitrary internal successor of the Miller
iteration. The incoming family can be much older than the last factor. -/
theorem unbounded_successor {ρ : Env M 0} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (before : UnboundedAt Z ω X b B R cut) : UnboundedAt Z ω X b D V U := by
  obtain_dep ⟨g, η, sat, H, j, chk, full, inj, hg, over⟩ :=
    successor_over Z hw ordered it succ hb hr hd hv gen
  have st := it.1.stages α B R hb hr
  have C := preserves_zfc_l st.order Z g
  obtain_dep ⟨w, hn, pos⟩ := (formula_iff C η).mp sat
  have nat := image_omega_l (hEN := C.1) j inj full zf
    (internal_foundation_l st.order zf g) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l C)) Y (j ω))
  have eq := C.1.eq_of_same_members w (j ω) (fun i => ⟨hn.2 _ nat.1 i, nat.2 _ hn.1 i⟩)
  subst w
  obtain_dep ⟨_, i, ci, ub⟩ := before
  have same : i = j := by
    funext x
    obtain_dep ⟨s, hs, _⟩ := zf_check_l M zf st.base x
    exact qval_unique_l (ci x s hs) (chk x s hs)
  subst i
  obtain ⟨pre, top⟩ := order_top C nat pos
  let Q := η.bound 1
  let J := η.bound 2
  have O : Cond_order_d (earlier) Q J Q := ⟨pre.1, pre.2, fun p _ pa =>
    (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) Q
      ((pos.2.2.2 p Q).mp pa).2.1).elim⟩
  obtain_dep ⟨q, hq⟩ := hg.inhabited
  have gt := hg.upward q _ hq top.1 (top.2 q (hg.proper q hq).1)
  obtain_dep ⟨k, ck, fk, ik⟩ := check_map_l O (ZFC.models_zf_l C) hg gt
  have Y := preserves_zfc_l O C hg
  have after := preserve_unbounded C nat pos hg Y k ck fk ik ub
  have row := it.1.stages β D V hd hv
  obtain_dep ⟨p, hp⟩ := gen.inhabited
  have gb := gen.upward p b hp row.base (row.top p (gen.proper p hp).1)
  obtain_dep ⟨e, ce, _, _⟩ := check_map_l row.order zf gen gb
  have L := preserves_zfc_l row.order Z gen
  refine ⟨L, e, ce, ?_⟩
  -- Interpret the same two-parameter formula in the two isomorphic quotients.
  let v : Fin 2 → M.Domain := Fin.cases X (fun _ => ω)
  let φ : Formula 1 2 := Values.unbFamily_m (.bound 1) .newest
  have transport := over.formula_l e (fun a => k (j a))
    (fun a => (gval_check_map_l row.order zf gen gb e ce a _).mpr rfl)
    (fun a => (gval_check_map_l O (ZFC.models_zf_l C) hg gt k ck (j a) _).mpr rfl)
    (fun _ _ _ => Gval_d.unique_l O (ZFC.models_zf_l C) hg) φ v ω
  let left : Env (later) 2 := ⟨fun i => e (v i), fun _ => e ω⟩
  let right : Env (extension_l (earlier) (ZFC.models_zf_l C) Q J Q H) 2 :=
    ⟨fun i => k (j (v i)), fun _ => k (j ω)⟩
  apply (Values.unbFamily_sat_l (pairing L) L.1 left (.bound 1) .newest).mp
  apply transport.mpr
  exact (Values.unbFamily_sat_l (pairing Y) Y.1 right (.bound 1) .newest).mpr after

end Miller

end InfinitaryCombinatorics.CountableSupport

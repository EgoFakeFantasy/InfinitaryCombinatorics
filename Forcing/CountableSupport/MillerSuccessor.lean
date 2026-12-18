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

/-- Two-parameter properties represented by a first-order formula.
The quotient parameter is always the check value of the original family. -/
def CheckedAt (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (ω X b D V : M.Domain) (U : M.Domain → Prop) : Prop :=
  ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
    (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧ P (later) ez (e ω) (e X)

/-- The step can use the entire check embedding of the original ground.
This matters when the witness on the new row has to be absorbed by an
older family, as in the Laver property. -/
theorem checked_across {cs : Bool} {ρ : Env M 0} {θ : UnarySchema 2} (spec : Definable.Ordered.{u} θ)
    (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (φ : Formula 1 2)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η φ ↔ P N C (η.bound 1) (η.bound 0))
    (step : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 3),
      Formula.satisfies η θ.code.erase → ∀ (j : M.Domain → N.Domain) (G : N.Domain → Prop),
      Function.Injective j → (∀ a y, N.mem y (j a) ↔ ∃ t, M.mem t a ∧ j t = y) →
      N.IsOmega (j ω) → Generic_d N (η.bound 1) (η.bound 2) (η.bound 1) G → P N C (j ω) (j X) →
      Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) ∧
      CheckedAt C P (j ω) (j X) (η.bound 0) (η.bound 1) (η.bound 2) G)
    (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs cs ω b (successor (Definable.nameSchema θ)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (before : CheckedAt Z P ω X b B R cut) : CheckedAt Z P ω X b D V U := by
  obtain_dep ⟨g, η, sat, H, j, chk, full, inj, hg, over⟩ :=
    successor_over_for Z hw spec it succ hb hr hd hv gen
  have st := it.1.stages α B R hb hr
  have C := preserves_zfc_l st.order Z g
  have nat := image_omega_l (hEN := C.1) j inj full zf
    (internal_foundation_l st.order zf g) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l C)) Y (j ω))
  obtain_dep ⟨_, i, ci, old⟩ := before
  have same : i = j := by
    funext x
    obtain_dep ⟨s, hs, _⟩ := zf_check_l M zf st.base x
    exact qval_unique_l (ci x s hs) (chk x s hs)
  subst i
  have top := (spec.valid _ C η sat).2
  let Q := η.bound 1
  let J := η.bound 2
  obtain_dep ⟨O, Y, k, ck, after⟩ := step _ C η sat j _ inj full nat hg old
  obtain_dep ⟨q, hq⟩ := hg.inhabited
  have gt := hg.upward q _ hq top.1 (top.2 q (hg.proper q hq).1)
  have row := it.1.stages β D V hd hv
  obtain_dep ⟨p, hp⟩ := gen.inhabited
  have gb := gen.upward p b hp row.base (row.top p (gen.proper p hp).1)
  obtain_dep ⟨e, ce, _, _⟩ := check_map_l row.order zf gen gb
  have L := preserves_zfc_l row.order Z gen
  refine ⟨L, e, ce, ?_⟩
  -- Interpret the same two-parameter formula in the two isomorphic quotients.
  let v : Fin 2 → M.Domain := Fin.cases X (fun _ => ω)
  have transport := over.formula_l e (fun a => k (j a))
    (fun a => (gval_check_map_l row.order zf gen gb e ce a _).mpr rfl)
    (fun a => (gval_check_map_l O (ZFC.models_zf_l C) hg gt k ck (j a) _).mpr rfl)
    (fun _ _ _ => Gval_d.unique_l O (ZFC.models_zf_l C) hg) φ v ω
  let left : Env (later) 2 := ⟨fun i => e (v i), fun _ => e ω⟩
  let right : Env (extension_l (earlier) (ZFC.models_zf_l C) Q J Q H) 2 :=
    ⟨fun i => k (j (v i)), fun _ => k (j ω)⟩
  exact (read _ L left).mp (transport.mpr ((read _ Y right).mpr after))

/-- Lift a one-step preservation theorem to an actual successor row.
Only the two checked parameters are transported through the isomorphism. -/
theorem checked_factor_for {cs : Bool} {ρ : Env M 0} {θ : UnarySchema 2} (spec : Definable.Ordered.{u} θ)
    (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (φ : Formula 1 2)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η φ ↔ P N C (η.bound 1) (η.bound 0))
    (step : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 3),
      Formula.satisfies η θ.code.erase → ∀ (w X : N.Domain) (G : N.Domain → Prop),
      N.IsOmega w → Generic_d N (η.bound 1) (η.bound 2) (η.bound 1) G → P N C w X →
      Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) ∧
      CheckedAt C P w X (η.bound 0) (η.bound 1) (η.bound 2) G)
    (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs cs ω b (successor (Definable.nameSchema θ)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (before : CheckedAt Z P ω X b B R cut) : CheckedAt Z P ω X b D V U :=
  checked_across Z spec P φ read (fun N C η sat j G _ _ =>
    step N C η sat (j ω) (j X) G) hw it succ hb hr hd hv gen before

theorem checked_factor {ρ : Env M 0} {θ : UnarySchema 2} (spec : Definable.Ordered.{u} θ)
    (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (φ : Formula 1 2)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η φ ↔ P N C (η.bound 1) (η.bound 0))
    (step : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 3),
      Formula.satisfies η θ.code.erase → ∀ (w X : N.Domain) (G : N.Domain → Prop),
      N.IsOmega w → Generic_d N (η.bound 1) (η.bound 2) (η.bound 1) G → P N C w X →
      Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) ∧
      CheckedAt C P w X (η.bound 0) (η.bound 1) (η.bound 2) G)
    (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema θ)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (before : CheckedAt Z P ω X b B R cut) : CheckedAt Z P ω X b D V U :=
  checked_factor_for Z spec P φ read step hw it succ hb hr hd hv gen before

/-- Miller instance of the common successor transport. -/
theorem checked_successor {ρ : Env M 0}
    (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (φ : Formula 1 2)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η φ ↔ P N C (η.bound 1) (η.bound 0))
    (step : ∀ (N : Structure.{u}) (C : N.Models ZFC) (w A T S X : N.Domain) (G : N.Domain → Prop),
      N.IsOmega w → Poset_d (pairing C) w A T S → Generic_d N A T A G →
      let E := extension_l N (ZFC.models_zf_l C) A T A G
      ∀ (Y : E.Models ZFC) (e : N.Domain → E.Domain),
      (∀ a s, Check_d N S a s → Qval_d N A T A G s (e a)) →
      (∀ a y, E.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y) → Function.Injective e →
      P N C w X → P E Y (e w) (e X))
    (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (before : CheckedAt Z P ω X b B R cut) : CheckedAt Z P ω X b D V U := by
  refine checked_factor Z ordered P φ read ?_ hw it succ hb hr hd hv gen before
  intro N C η sat a X G hw hg old
  obtain_dep ⟨w, hn, pos⟩ := (formula_iff C η).mp sat
  have eq := Structure.IsOmega.eq_l C.1 hn hw
  subst w
  obtain ⟨pre, top⟩ := order_top C hw pos
  let Q := η.bound 1
  have O : Cond_order_d N Q (η.bound 2) Q := ⟨pre.1, pre.2, fun p _ pa =>
    (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) Q
      ((pos.2.2.2 p Q).mp pa).2.1).elim⟩
  obtain_dep ⟨q, hq⟩ := hg.inhabited
  have gt := hg.upward q _ hq top.1 (top.2 q (hg.proper q hq).1)
  obtain_dep ⟨k, ck, fk, ik⟩ := check_map_l O (ZFC.models_zf_l C) hg gt
  have Y := preserves_zfc_l O C hg
  exact ⟨O, Y, k, ck, step N C a _ _ _ X G hw pos hg Y k ck fk ik old⟩

/-- Preservation across an arbitrary internal successor of the Miller
iteration. The incoming family can be much older than the last factor. -/
theorem unbounded_successor {ρ : Env M 0} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (before : UnboundedAt Z ω X b B R cut) : UnboundedAt Z ω X b D V U := by
  exact checked_successor Z (fun _ C w X => UnboundedFamily (pairing C) w X)
    (Values.unbFamily_m (.bound 1) .newest)
    (fun _ C η => Values.unbFamily_sat_l (pairing C) C.1 η (.bound 1) .newest)
    (fun _ C _ _ _ _ X _ wn pos gen => preserve_unbounded C wn pos gen (B := X))
    hw it succ hb hr hd hv gen before

end Miller

end InfinitaryCombinatorics.CountableSupport

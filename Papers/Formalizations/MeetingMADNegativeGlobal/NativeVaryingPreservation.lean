import SlalomIteration
import SuccessorOver
import NamedStep
import CountableSupport
import YesMetaZFC.Model.Forcing.Boolean.DenseGround
import YesMetaZFC.Model.Forcing.TwoStep.FactorExtension
import YesMetaZFC.Model.Forcing.Ground.OrderCongruence

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {B R C S D V α β b A T t : M.Domain} {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "earlier" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U

variable {φ : UnarySchema 2} {ρ : Env M 0} {ω δ F K : M.Domain}

/-- Factor the actual successor quotient over all ground parameters.
The first filter is literally the cut of the row generic. The second
order is the one defined by the stage formula, including its coding. -/
theorem actual_successor_over (sys : Row_system_d pairs δ F K b)
    (step : Row_next_d M α B R b A T t D V)
    (nt : Name_d M B T) (nu : Name_d M B t)
    (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b)
    (force : Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l A T t) b)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U) :
    ∃ (g : Generic_d M B R B cut) (Q J u : (earlier).Domain),
      Qval_d M B R B cut A Q ∧ Qval_d M B R B cut T J ∧ Qval_d M B R B cut t u ∧
      Top_d (M := earlier) Q J u ∧
      ∃ (H : (earlier).Domain → Prop) (j : M.Domain → (earlier).Domain),
        (∀ x s, Check_d M b x s → Qval_d M B R B cut s (j x)) ∧
        (∀ a y, y ∈ j a ↔ ∃ x, M.mem x a ∧ j x = y) ∧ Function.Injective j ∧
        Generic_d (earlier) Q J Q H ∧
        Miso_over_d (later)
          (extension_l (earlier) (preserves_zf_l (sys.stages α B R hb hr).order zf g) Q J Q H)
          (Gval_d M D V D U) (fun x => Gval_d (earlier) Q J Q H (j x)) := by
  have st := sys.stages α B R hb hr
  have L := (sys.stages β D V hd hv).order
  have link := sys.links α β B R D V hb hr hd hv (fun i hi => (succ i).mpr (Or.inl hi))
  obtain_dep ⟨W, C, S, _, two, repr⟩ := step
  obtain_dep ⟨P, bij, edge, ord⟩ := row_repr_map_l zf two st.rows repr
  have O := row_repr_order_l zf two st.rows repr L
  have pull := repr_generic Z O L bij ord gen
  obtain_dep ⟨p, hp⟩ := gen.inhabited
  have iso := (repr_reg Z L bij ord).dense_ground_l zf O L bij.1.1.1.2 gen hp (by
    intro q hq
    obtain_dep ⟨c, _, cq⟩ := bij.2 q hq.1
    exact ⟨c, q, cq, L.refl q hq.1⟩)
  have data := two_step_factors_over_l st.order zf two O nt pre pull
  dsimp only at data
  rw [first_eq Z st.order link two bij edge gen] at data
  obtain_dep ⟨g, gb, Q, J, J', vq, vj, rel, _, hg, j, chk, full, inj, over⟩ := data
  obtain_dep ⟨u, vu⟩ := name_value_l (R := R) (z := B) (U := cut) nu
  have sat := (forcing_closed_truth_l zf st.order g
    (top_m (.bound 1) (.bound 2) .newest) (top_m_freeClosed _ _ _ rfl rfl rfl)
    (top_env_l A T t) (top_env_l (M := earlier) Q J u)
    (Fin.cases vu (Fin.cases vq (Fin.cases vj (fun i => Fin.elim0 i))))).mp
    ⟨b, gb, force⟩
  have top := (top_sat_l (preserves_zfc_l st.order Z g).1
    (top_env_l (M := earlier) Q J u) (.bound 1) (.bound 2) .newest).mp sat
  have same (x y : (earlier).Domain) (hx : x ∈ Q) (hy : y ∈ Q) :
      Entry_d (earlier) x y J' ↔ Entry_d (earlier) x y J :=
    ⟨fun h => ((rel x y).mp h).2.2, fun h => (rel x y).mpr ⟨hx, hy, h⟩⟩
  let H := Second_generic_d M zf B R B cut (Pull_generic_d M P U) Q J
  have back := extension_order_congr_l (z := Q) (G := H) (preserves_zf_l st.order zf g) same
  exact_pack ⟨g, Q, J, u, vq, vj, vu, top, H, j, chk, full, inj, (generic_order_l same H).mp hg,
    (iso.symm_l.trans_l over).trans_l (back.comp_l j)⟩




variable {n : Nat} {ψ₀ : BinarySchema (n+4)} {ρ₀ : Env M n}

/-- Decode actual predecessor names of an arbitrary proper named factor. -/
theorem actual_decode_row {countable : Bool}
    (hw : M.IsOmega ω) (factor : OrderedFactor ψ₀ ρ₀)
    (it : Row_iteration_d pairs countable ω b (successor ψ₀) ρ₀ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hc : Entry_d M β D F) (hs : Entry_d M β V K) :
    ∃ A T t, Row_next_d M α B R b A T t D V ∧
      names ψ₀ ρ₀ B R b A T t ∧ Name_d M B A ∧ Name_d M B T ∧ Name_d M B t ∧
      Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b ∧
      Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l A T t) b := by
  obtain_dep ⟨F',K',hf,hk,part,action⟩ :=
    row_iteration_step_l zf hw (order_rule_for Z countable hw factor) it hc hs
  have ord := part.1.conditions.1.mem succ.predecessor_mem
  rcases action with ⟨_,next⟩ | lim
  · rw [row_rule_env_cons_l ρ₀ β F' K' b] at next
    obtain_dep ⟨a,P,L,A,T,t,ha,hp,hl,raw,step⟩ :=
      (successor_denote Z ψ₀ ρ₀ β F' K' b D V).mp next
    have eq := Structure.SuccessorOf.predecessor_eq Z.1 ord succ ha
    subst a
    have ep := it.1.conditions.2.1.2 α P B ((hf.2 α P).mp hp).2 hb
    have el := it.1.relations.2.1.2 α L R ((hk.2 α L).mp hl).2 hr
    subst P L
    obtain_dep ⟨A',T',t',_,na,nt,nu,pre,top,unique⟩ :=
      factor α B R b (it.1.stages α B R hb hr)
    obtain ⟨rfl,rfl,rfl⟩ := unique A T t raw
    exact ⟨A,T,t,step,raw,na,nt,nu,pre,top⟩
  · exact (successor_not_union_l ord succ lim.sup).elim

/-- Dropping only the properness assertion preserves the actual same name
codes and their uniqueness. -/
theorem actual_ordered_factor (factor : ProperFactor ψ₀ ρ₀) :
    OrderedFactor ψ₀ ρ₀ := by
  intro α B R b st
  obtain_dep ⟨A,T,t,raw,na,nt,nu,ord,top,_,uniq⟩ := factor α B R b st
  exact ⟨A,T,t,raw,na,nt,nu,ord,top,uniq⟩
namespace Narrow

/-- Local Laver capture for one evaluated factor only. Unlike `Step`,
this does not require a fixed definitional schema for the entire iteration. -/
def LocalCapture (N : Structure.{u}) (C : N.Models ZFC) (Q J u : N.Domain) : Prop :=
  Cond_order_d N Q J Q ∧ ∀ (w : N.Domain) (G : N.Domain → Prop),
    N.IsOmega w → Generic_d N Q J Q G →
    let L := extension_l N (ZFC.models_zf_l C) Q J Q G
    ∃ (Y : L.Models ZFC) (e : N.Domain → L.Domain),
      (∀ a s, Check_d N u a s → Qval_d N Q J Q G s (e a)) ∧
      (∀ a y, L.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      ∀ X, Tests_d (pairing C) w X → Captured_d (pairing Y) (e w) (e X)

variable {X : M.Domain}

/-- True successor row transfer with arbitrary name codes. -/
theorem actual_successor_capture (hw : M.IsOmega ω)
    (family : Tests_d pairs ω X)
    (sys : Row_system_d pairs δ F K b)
    (step : Row_next_d M α B R b A T t D V)
    (nt : Name_d M B T) (nu : Name_d M B t)
    (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b)
    (force : Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l A T t) b)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (loc : ∀ (g : Generic_d M B R B cut) (Q J u : (earlier).Domain),
      Qval_d M B R B cut A Q → Qval_d M B R B cut T J → Qval_d M B R B cut t u →
      LocalCapture (earlier) (preserves_zfc_l (sys.stages α B R hb hr).order Z g) Q J u)
    (before : Miller.CheckedAt Z Property ω X b B R cut) :
    Miller.CheckedAt Z Property ω X b D V U := by
  obtain_dep ⟨g, Q, J, u, vq, vj, vu, top, H, j, chk, full, inj, hg, over⟩ :=
    actual_successor_over Z sys step nt nu pre force succ hb hr hd hv gen
  have st := sys.stages α B R hb hr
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
  obtain ⟨O,bounds⟩  := loc g Q J u vq vj vu
  obtain_dep ⟨Y,k,ck,all,ki,captured⟩ := bounds (j ω) H nat hg
  have after := compose Z C j inj full hw nat family old Y k ki all
    captured
  obtain_dep ⟨q, hq⟩ := hg.inhabited
  have gt := hg.upward q _ hq top.1 (top.2 q (hg.proper q hq).1)
  have row := sys.stages β D V hd hv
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
    (fun _ _ _ => Gval_d.unique_l O (ZFC.models_zf_l C) hg) formula v ω
  let left : Env (later) 2 := ⟨fun i => e (v i), fun _ => e ω⟩
  let right : Env (extension_l (earlier) (ZFC.models_zf_l C) Q J Q H) 2 :=
    ⟨fun i => k (j (v i)), fun _ => k (j ω)⟩
  exact (read _ L left).mp (transport.mpr ((read _ Y right).mpr after))



variable {n : Nat} {ψ : BinarySchema (n+4)} {ρ' : Env M n}

/-- Only evaluated single factors are assumed to capture slaloms. The factor
schema may depend on all preceding iteration history, via its six name
arguments and the ground parameters. -/
def LocallyLaverFactor (ψ : BinarySchema (n+4)) (ρ' : Env M n) : Prop :=
  ∀ α B R b (st : Row_stage_d M α B R b) A T t,
    names ψ ρ' B R b A T t →
    ∀ (G : M.Domain → Prop) (gen : Generic_d M B R B G),
      let N := extension_l M zf B R B G
      ∀ Q J u : N.Domain, Qval_d M B R B G A Q →
        Qval_d M B R B G T J → Qval_d M B R B G t u →
        LocalCapture N (preserves_zfc_l st.order Z gen) Q J u

/-- Countable-support Laver preservation for an actual iteration of
possibly varying named proper factors. No limit-stage preservation
premise is used. -/
theorem actual_varying_iteration_capture
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (factor : ProperFactor ψ ρ')
    (laver : LocallyLaverFactor Z ψ ρ')
    (family : Tests_d pairs ω X)
    (it : Row_iteration_d pairs true ω b (successor ψ) ρ' δ F K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K)
    (gen : Generic_d M D V D U) : Miller.CheckedAt Z Property ω X b D V U := by
  obtain ⟨rule,pr⟩ := rules Z hw factor
  apply iteration Z enum onto hw family rule pr it _ hd hv gen
  intro i j B R D V succ hb hr hd hv G gen before
  obtain_dep ⟨F',K',hf,hk,part,action⟩ :=
    row_iteration_step_l zf hw rule it hd hv
  have ord := part.1.conditions.1.mem succ.predecessor_mem
  rcases action with ⟨_,next⟩ | lim
  · rw [row_rule_env_cons_l ρ' i F' K' b] at next
    obtain_dep ⟨a,P,L,A,T,t,ha,hp,hl,raw,step⟩ :=
      (successor_denote Z ψ ρ' i F' K' b D V).mp next
    have eq := Structure.SuccessorOf.predecessor_eq Z.1 ord succ ha
    subst a
    have ep := it.1.conditions.2.1.2 j P B ((hf.2 j P).mp hp).2 hb
    have el := it.1.relations.2.1.2 j L R ((hk.2 j L).mp hl).2 hr
    subst P L
    obtain_dep ⟨A',T',t',_,_,nt,nu,pre,top,_,unique⟩ :=
      factor j B R b (it.1.stages j B R hb hr)
    obtain ⟨rfl,rfl,rfl⟩ := unique A T t raw
    exact actual_successor_capture Z hw family it.1 step nt nu pre top succ hb hr hd hv gen
      (fun g => laver j B R b (it.1.stages j B R hb hr) A T t raw _ g) before
  · exact (successor_not_union_l ord succ lim.sup).elim

/-- Construct the actual named CS iteration. Properness of every row,
bounded reading of every real, and Laver capture for every final generic
are simultaneous consequences of the single-factor data. -/
theorem actual_varying_iteration_with_capture
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {κ cf : M.Domain} (hw : M.IsOmega ω) (hc : M.IsCofinality pairs cf κ)
    (large : M.mem ω cf) (factor : ProperFactor ψ ρ')
    (laver : LocallyLaverFactor Z ψ ρ') :
    ∃ δ b F K D V, M.SuccessorOf δ κ ∧
      Row_iteration_d pairs true ω b (successor ψ) ρ' δ F K ∧
      Entry_d M κ D F ∧ Entry_d M κ V K ∧
      (∀ α B R, Entry_d M α B F → Entry_d M α R K → Proper_d pairs ω B R B) ∧
      ∀ G, Generic_d M D V D G → Reads Z ω κ F K b D V G ∧
        ∀ X, Tests_d pairs ω X → Miller.CheckedAt Z Property ω X b D V G := by
  obtain_dep ⟨δ,b,F,K,D,V,hs,it,hd,hv,proper,reads⟩ := iterate Z hw hc large factor
  exact ⟨δ,b,F,K,D,V,hs,it,hd,hv,proper,fun G gen =>
    ⟨reads G gen, fun X family =>
      actual_varying_iteration_capture Z enum onto hw factor laver family it hd hv gen⟩⟩

end Narrow
#print axioms actual_successor_over
#print axioms actual_decode_row
#print axioms actual_ordered_factor
#print axioms Narrow.actual_successor_capture
#print axioms Narrow.actual_varying_iteration_capture
#print axioms Narrow.actual_varying_iteration_with_capture
end InfinitaryCombinatorics.CountableSupport

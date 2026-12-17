import SuccessorGeneric
import DefinableFactor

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

/-- Transport the second generic from a successor row into any later
row, using commutativity of the embeddings on *all* earlier names. -/
theorem lift_generic (O : Cond_order_d M B R B) (L : Cond_order_d M C S C)
    (link : Row_link_d pairs α B R C S) (step : Row_next_d M α B R b A T t C S)
    (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b)
    {j k} (h : PrefixMap Z B R D V U j) (g : PrefixMap Z C S D V U k)
    {Q J : (earlier).Domain} (va : Qval_d M B R B cut A Q) (vt : Qval_d M B R B cut T J) :
    ∃ H, (later).MemberSubset H (j Q) ∧ Generic_d (earlier) Q J Q (fun q => j q ∈ H) := by
  obtain_dep ⟨i, comm, inj, full, names⟩ := PrefixMap.factor Z h g link
  have recover (G : M.Domain → Prop) (eq : (fun p => M.mem p B ∧ (M.mem p C ∧ U p)) = G)
      (gen : Generic_d M B R B G) (zfc : (extension_l M zf B R B G).Models ZFC)
      (f : (extension_l M zf B R B G).Domain →
        (extension_l M zf C S C (fun p => M.mem p C ∧ U p)).Domain)
      (inj : Function.Injective f) (full : ∀ a y, y ∈ f a ↔ ∃ c, c ∈ a ∧ f c = y)
      (names : ∀ a s, Qval_d M B R B G s a → Qval_d M C S C (fun p => M.mem p C ∧ U p) s (f a))
      {Q J} (va : Qval_d M B R B G A Q) (vt : Qval_d M B R B G T J) :
      ∃ H : Name_quot_l M C S C (fun p => M.mem p C ∧ U p), (∀ x, x ∈ H → x ∈ f Q) ∧
        Generic_d (extension_l M zf B R B G) Q J Q (fun q => f q ∈ H) := by
    subst G
    exact successor_generic Z O L link step pre g.generic (j := f) ⟨gen, zfc, inj, full, names⟩ va vt
  have eq : (fun p => M.mem p B ∧ (M.mem p C ∧ U p)) = (fun p => M.mem p B ∧ U p) :=
    funext fun p => propext ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, link.mem _ h.1, h.2⟩⟩
  obtain_dep ⟨H, sub, gen⟩ := recover _ eq h.generic h.zfc i inj full names va vt
  refine ⟨k H, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (g.full H x).mp hx
    rw [← comm]
    exact (image_member_l k g.injective g.full).mpr (sub y hy)
  · have same : (fun q => j q ∈ k H) = (fun q => i q ∈ H) := by
      funext q
      rw [← comm]
      exact propext (image_member_l k g.injective g.full)
    rw [same]
    exact gen

variable {φ : UnarySchema 2} {ρ : Env M 0} {ω δ F K : M.Domain}

/-- Decode the iteration at a specified successor, identifying the
actual names picked by the ground recursion. -/
theorem decode_row_for {countable : Bool} (hw : M.IsOmega ω) (spec : Definable.Ordered.{u} φ)
    (it : Row_iteration_d pairs countable ω b (successor (Definable.nameSchema φ)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hc : Entry_d M β C F) (hs : Entry_d M β S K) :
    ∃ A T t, Row_next_d M α B R b A T t C S ∧
      Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b ∧
      names (Definable.nameSchema φ) ρ B R b A T t := by
  have factor := Definable.ordered_factor Z φ spec ρ
  obtain_dep ⟨F', K', hf, hk, part, action⟩ :=
    row_iteration_step_l zf hw (order_rule_for Z countable hw factor) it hc hs
  have ord := part.1.conditions.1.mem succ.predecessor_mem
  rcases action with ⟨_, next⟩ | lim
  · rw [row_rule_env_cons_l ρ β F' K' b] at next
    obtain_dep ⟨a, P, L, A, T, t, ha, hp, hl, raw, step⟩ :=
      (successor_denote Z _ ρ β F' K' b C S).mp next
    have eq := Structure.SuccessorOf.predecessor_eq Z.1 ord succ ha
    subst a
    have ep := it.1.conditions.2.1.2 α P B ((hf.2 α P).mp hp).2 hb
    have el := it.1.relations.2.1.2 α L R ((hk.2 α L).mp hl).2 hr
    subst P L
    obtain_dep ⟨X, Y, u, _, _, _, _, pre, _, unique⟩ := factor α B R b (it.1.stages α B R hb hr)
    obtain ⟨rfl, rfl, rfl⟩ := unique A T t raw
    exact ⟨A, T, t, step, pre, raw⟩
  · exact (successor_not_union_l ord succ lim.sup).elim

theorem decode_row (hw : M.IsOmega ω) (spec : Definable.Ordered.{u} φ)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema φ)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hc : Entry_d M β C F) (hs : Entry_d M β S K) :
    ∃ A T t, Row_next_d M α B R b A T t C S ∧
      Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b ∧
      names (Definable.nameSchema φ) ρ B R b A T t :=
  decode_row_for Z hw spec it succ hb hr hc hs

/-- Inside the final extension the image of the prefix forcing carries
a filter meeting every dense set of the prefix. The formula is evaluated
in that prefix, with its own power sets and its own natural numbers. -/
theorem factor_at_for {countable : Bool} {γ} (hw : M.IsOmega ω) (spec : Definable.Ordered.{u} φ)
    (it : Row_iteration_d pairs countable ω b (successor (Definable.nameSchema φ)) ρ δ F K)
    (succ : M.SuccessorOf β α) (le : M.MemberSubset β γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K) (hc : Entry_d M β C F) (hs : Entry_d M β S K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    {j} (h : PrefixMap Z B R D V U j) :
    ∃ η : Env (earlier) 3, Formula.satisfies η φ.code.erase ∧
      ∃ H, (later).MemberSubset H (j (η.bound 1)) ∧
        Generic_d (earlier) (η.bound 1) (η.bound 2) (η.bound 1) (fun q => j q ∈ H) := by
  obtain_dep ⟨A, T, t, step, pre, raw⟩ := decode_row_for Z hw spec it succ hb hr hc hs
  obtain_dep ⟨nt, na, nu, _, _, _, _, _, force⟩ := (Definable.decode Z φ ρ B R b A T t).mp raw
  have O := (it.1.stages α B R hb hr).order
  have L := (it.1.stages β C S hc hs).order
  have link := it.1.links α β B R C S hb hr hc hs (fun i hi => (succ i).mpr (Or.inl hi))
  obtain_dep ⟨k, g⟩ := prefix_model Z L (it.1.stages γ D V hd hv).order
    (it.1.links β γ C S D V hc hs hd hv le) gen
  obtain_dep ⟨Q, vq⟩ := name_value_l (R := R) (z := B) (U := cut) na
  obtain_dep ⟨J, vj⟩ := name_value_l (R := R) (z := B) (U := cut) nt
  obtain_dep ⟨u, vu⟩ := name_value_l (R := R) (z := B) (U := cut) nu
  let η : Env (earlier) 3 := (((Definable.nilEnv Q).push J).push Q).push u
  let σ := (((Definable.nilEnv B).push T).push A).push t
  have vals : ∀ i, Qval_d M B R B cut (σ.bound i) (η.bound i) :=
    Fin.cases vu (Fin.cases vq (Fin.cases vj (fun i => Fin.elim0 i)))
  obtain_dep ⟨p, hp⟩ := h.generic.inhabited
  have sat := (forcing_closed_truth_l zf O h.generic φ.code.erase φ.code.closed σ η vals).mp
    ⟨p, hp, force p hp.1 (h.generic.proper p hp).2⟩
  exact ⟨η, sat, lift_generic Z O L link step pre h g vq vj⟩

theorem factor_at {γ} (hw : M.IsOmega ω) (spec : Definable.Ordered.{u} φ)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema φ)) ρ δ F K)
    (succ : M.SuccessorOf β α) (le : M.MemberSubset β γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K) (hc : Entry_d M β C F) (hs : Entry_d M β S K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    {j} (h : PrefixMap Z B R D V U j) :
    ∃ η : Env (earlier) 3, Formula.satisfies η φ.code.erase ∧
      ∃ H, (later).MemberSubset H (j (η.bound 1)) ∧
        Generic_d (earlier) (η.bound 1) (η.bound 2) (η.bound 1) (fun q => j q ∈ H) :=
  factor_at_for Z hw spec it succ le hb hr hc hs hd hv gen h

end InfinitaryCombinatorics.CountableSupport

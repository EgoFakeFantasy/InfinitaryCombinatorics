import Formalizations.MeetingMADNegativeGlobal.NativeIndexedPreservation
import Formalizations.MeetingMADNegativeGlobal.NativeVaryingPreservation

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace IndexedFactor

variable {ω κ γ P δ F K b α D V : M.Domain}
variable {n : Nat} {ψ : BinarySchema (n+7)} {ρ : Env M n}

/-- Local separativity of an evaluated varying factor (no row assumption). -/
def LocallySeparative (ψ : BinarySchema (n+7)) (ρ : Env M n) : Prop :=
  ∀ β F K B R b (sys : Row_system_d pairs β F K b) α
    (_succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K) A T t,
    names ψ ρ β F K B R b A T t →
    ∀ (G : M.Domain → Prop) (gen : Generic_d M B R B G),
      let N := extension_l M zf B R B G
      ∀ Q J : N.Domain, Qval_d M B R B G A Q →
        Qval_d M B R B G T J → Separative_d N Q J

/-- Local real-sized carrier of an evaluated varying factor. -/
def LocallyRealSized (ψ : BinarySchema (n+7)) (ρ : Env M n) : Prop :=
  ∀ β F K B R b (sys : Row_system_d pairs β F K b) α
    (_succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K) A T t,
    names ψ ρ β F K B R b A T t →
    ∀ (G : M.Domain → Prop) (gen : Generic_d M B R B G),
      let N := extension_l M zf B R B G
      let z := preserves_zfc_l (sys.stages α B R hb hr).order Z gen
      ∀ Q : N.Domain, Qval_d M B R B G A Q →
      ∀ w H k, N.IsOmega w → N.IsPowerSetOf H w →
        N.IsInfiniteCardinal (pairing z) w k →
        N.CardinalLessOrEqual (pairing z) H k → N.CardinalLessOrEqual (pairing z) Q k
theorem sep_next (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (spec : Ordered Z ψ ρ) (factor : LocallySeparative Z ψ ρ)
    (it : Row_iteration_d pairs true ω b (successor ψ) ρ δ F K)
    {i} (succ : M.SuccessorOf α i) (hd : Entry_d M α D F) (hv : Entry_d M α V K)
    (ih : RowSep_d M F K i) : Separative_d M D V := by
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z it.1 hd succ.predecessor_mem
  obtain_dep ⟨F',K',sys,hb',hr',A,T,t,step,raw,na,nt,nu,pre,force⟩ :=
    decode_row Z hw spec it succ hb hr hd hv
  obtain_dep ⟨W, C, S, _, two, repr⟩ := step
  have st := it.1.stages i B R hb hr
  have L := row_repr_order_l zf two st.rows repr (it.1.stages α D V hd hv).order
  obtain_dep ⟨J, bij, _, ord⟩ := row_repr_map_l zf two st.rows repr
  apply repr_separative Z bij ord
  apply two_separative Z enum onto st.order two L nt (ih _ _ hb hr)
  intro U gen gb Q H vq vh
  exact factor α F' K' B R b sys i succ hb' hr' A T t raw U gen Q H vq vh

theorem row_separative (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (spec : Ordered Z ψ ρ) (factor : LocallySeparative Z ψ ρ)
    (it : Row_iteration_d pairs true ω b (successor ψ) ρ δ F K)
    (hd : Entry_d M α D F) (hv : Entry_d M α V K) : Separative_d M D V := by
  let η := ((Definable.nilEnv F).push F).push K
  let ψ : UnarySchema 2 := { code := closedₛ rowSep_m (.bound 2) (.bound 1) .newest }
  have read i : ψ.denote η i ↔ RowSep_d M F K i :=
    readₛ rowSep_sat_l M Z.1 (η.push i) (.bound 2) (.bound 1) .newest
  apply (read α).mp ?_ D V hd hv
  apply (it.1.conditions.1.mem ((it.1.conditions.2.2 α).mpr ⟨D, hd⟩)).induction (ψ.denote η)
  · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d zf ψ.neg η α
    exact ⟨C, fun i => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using hC i⟩
  intro i _ ih
  apply (read i).mpr
  intro B R hb hr
  obtain_dep ⟨F', K', _, cut, _, action⟩ := row_iteration_step_l zf hw
    (order_rule_for Z true hw spec) it hb hr
  rcases action with ⟨⟨j, succ⟩, _⟩ | lim
  · exact sep_next Z enum onto hw spec factor it succ hb hr ((read j).mp (ih j succ.predecessor_mem))
  · exact sep_limit Z it.1 hb hr cut lim (fun j hj => (read j).mp (ih j hj))

theorem successor_basis_for {countable : Bool} (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (spec : Ordered Z ψ ρ) (small : LocallyRealSized Z ψ ρ)
    (it : Row_iteration_d pairs countable ω b (successor ψ) ρ δ F K)
    {i B R} (succ : M.SuccessorOf α i) (hd : Entry_d M α D F) (hv : Entry_d M α V K)
    (hb : Entry_d M i B F) (hr : Entry_d M i R K) (proper : Proper_d pairs ω B R B)
    (ih : HasBasis_d pairs B R κ) : HasBasis_d pairs D V κ := by
  obtain_dep ⟨id, bij⟩ := ZF.exists_identityBijection zf pairs ω
  have wk := (one.2 ω (hw.isOrdinal kp)).mpr ⟨id, bij.1⟩
  have inf : M.IsInfiniteCardinal pairs ω κ :=
    ⟨ch.1, ZF.exists_inclusionInjection zf pairs (one.1.transitive.memberSubset wk)⟩
  obtain_dep ⟨F',K',sys,hb',hr',A,T,t,step,raw,na,nt,nu,pre,force⟩ :=
    decode_row Z hw spec it succ hb hr hd hv
  obtain_dep ⟨W, C, S, _, two, repr⟩ := step
  have st := it.1.stages i B R hb hr
  have L := row_repr_order_l zf two st.rows repr (it.1.stages α D V hd hv).order
  obtain_dep ⟨J, equiv, _, ord⟩ := row_repr_map_l zf two st.rows repr
  obtain_dep ⟨E, basis⟩ := ih
  obtain_dep ⟨w, cw, nw, _⟩ := zf_check_l M zf st.base κ
  apply repr_basis Z one.1 equiv ord
  suffices ∃ f, Inj_name_d M B R B b A w f by
    obtain_dep ⟨f, inj⟩ := this
    exact two_basis Z hw inf st.order two L nt inj cw basis
  apply injection_name Z enum onto st.order st.base na nw
  intro U gen gb Q H vq vh
  let N := extension_l M zf B R B U
  have ez := preserves_zfc_l st.order Z gen
  have zn := ZFC.models_zf_l ez
  obtain_dep ⟨e, check, full, inj⟩ := check_map_l st.order zf gen gb
  have nat := image_omega_l (hEN := zn.1) e inj full zf
    (internal_foundation_l st.order zf gen) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP zn) T (e ω))
  obtain_dep ⟨Y, py⟩ := ZF.exists_powerSet zn (e ω)
  have cap := proper_continuum Z hw power ch inf basis.2.1 basis.2.2 st.order proper
    gen gb ez e check full inj nat py
  have first := proper_omega_one_l st.order Z gen hw proper gb e inj full check one
  have large : N.IsInfiniteCardinal (pairing ez) (e ω) (e κ) :=
    ⟨first.isCardinal zn (pairing ez), ZF.exists_inclusionInjection zn (pairing ez)
      (first.1.transitive.memberSubset ((image_member_l e inj full).mpr wk))⟩
  have eq := qval_unique_l vh (check κ w cw)
  subst H
  exact small α F' K' B R b sys i succ hb' hr' A T t raw U gen Q vq _ _ _ nat py large cap

theoremₛ density_of_rows {countable : Bool} (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (spec : Ordered Z ψ ρ) (small : LocallyRealSized Z ψ ρ)
    (sep : countable = true → LocallySeparative Z ψ ρ)
    (proper : ∀ i B R, Entry_d M i B F → Entry_d M i R K → Proper_d pairs ω B R B)
    (it : Row_iteration_d pairs countable ω b (successor ψ) ρ δ F K) :
    PrefixDensity pairs γ F K κ := by
  have rule := order_rule_for Z countable hw spec
  have inf := (successor_facts Z hw one two).2.2.1
  let η := (((Definable.nilEnv F).push F).push K).push κ
  let ψ : UnarySchema 3 := { code := closedₛ rowBasis_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i : ψ.denote η i ↔ RowBasis_d pairs F K κ i :=
    readₛ rowBasis_sat_l pairs Z.1 (η.push i) (.bound 3) (.bound 2) (.bound 1) .newest
  intro α D V ha hd hv
  apply (read α).mp ?_ D V hd hv
  apply (two.1.mem ha).inductionWithin (ψ.denote η)
  · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d zf ψ.neg η α
    exact ⟨C, fun i => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using hC i⟩
  intro i ord le ih
  have hi := le.elim (fun eq => eq.symm ▸ ha) (fun ia => two.1.transitive α ha i ia)
  apply (read i).mpr
  intro B R hb hr
  obtain_dep ⟨F', K', cutF, cut, part, action⟩ := row_iteration_step_l zf hw rule it hb hr
  rcases action with ⟨⟨j, succ⟩, _⟩ | lim
  · obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z it.1 hb succ.predecessor_mem
    exact successor_basis_for Z enum onto hw one power ch spec small it succ hb hr hc hs
      (proper j C S hc hs) ((read j).mp (ih j succ.predecessor_mem) C S hc hs)
  have den : PrefixDensity pairs i F K κ :=
    fun j U T hj hu ht => (read j).mp (ih j hj) U T hu ht
  have size := (two.2 i ord).mp hi
  cases countable with
  | true =>
    exact limit_basis Z hw power ch inf size it.1 hb hr cut lim
      (fun _ _ _ _ hu ht => row_separative Z enum onto hw spec (sep rfl) it hu ht)
      den (proper i B R hb hr) it.2.1
  | false =>
    by_cases ne : ∃ j, M.mem j i
    · obtain_dep ⟨E,ed,smallE,cover⟩ := basis_union Z hw inf size it.1 hb hr den
      refine ⟨E,ed,smallE,fun p hp => ?_⟩
      obtain_dep ⟨j,C,hc,pc⟩ :=
        row_lim_bounded_l zf part.1 hw lim.sup ne ((lim.conditions p).mp hp)
      obtain ⟨ji,hj⟩ := (cutF.2 j C).mp hc
      obtain_dep ⟨T,ht⟩ := (it.1.relations.2.2 j).mp ((it.1.conditions.2.2 j).mpr ⟨C,hj⟩)
      obtain_dep ⟨d,de,dc,dp⟩ := cover j C T ji hj ht p pc
      have link := it.1.links j i C T B R hj ht hb hr (ord.transitive.memberSubset ji)
      exact ⟨d,⟨ed d de,fun eq => KP.mem_irrefl_d kp B (eq ▸ ed d de),
        (link.order d p dc pc).mpr dp⟩,de⟩
    exact zero_basis Z hw inf cut lim ne

theorem countable_density (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (spec : Proper Z ψ ρ) (small : LocallyRealSized Z ψ ρ) (sep : LocallySeparative Z ψ ρ)
    (it : Row_iteration_d pairs true ω b (successor ψ) ρ δ F K) :
    PrefixDensity pairs γ F K κ := by
  obtain ⟨rule, pr⟩ := rules Z hw spec
  have proper := row_iteration_proper_l Z hw rule pr it
  exact density_of_rows Z enum onto hw one two power ch (ordered Z spec) small (fun _ => sep) proper it



variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Under CH the actual varying proper/separative/real-sized CS
iteration to the second uncountable ordinal has all proper prefix
bases of size ω₁, and preserves both successor cardinals and the
regularity of the second, with final continuum at most ω₂. -/
theorem two_model_with_density
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (factor : Proper Z ψ ρ)
    (small : LocallyRealSized Z ψ ρ) (sep : LocallySeparative Z ψ ρ)
    (it : Row_iteration_d pairs true ω b (successor ψ) ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    PrefixDensity pairs γ F K κ ∧
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := pairing ez
      (later).IsHartogsNumber I (e κ) (e ω) ∧
      (later).IsHartogsNumber I (e γ) (e κ) ∧
      (later).IsRegularCardinal I (e γ) ∧
      ∃ Q, (later).IsPowerSetOf Q (e ω) ∧
        (later).CardinalLessOrEqual I Q (e γ) := by
  have density := countable_density Z enum onto hw one two power ch factor small sep it
  refine ⟨density,?_⟩
  obtain ⟨rule,pr⟩ := rules Z hw factor
  have st := it.1.stages γ D V hd hv
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l st.order zf gen gb
  let ez := preserves_zfc_l st.order Z gen
  have nat := image_omega_l (hEN := ez.1) e inj all zf (internal_foundation_l st.order zf gen)
    hw (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e ω))
  exact ⟨ez,e,chk,all,inj,nat,
    two_model Z hw one two power ch rule pr it density hd hv gen ez e chk all inj nat⟩

#print axioms sep_next
#print axioms row_separative
#print axioms successor_basis_for
#print axioms density_of_rows
#print axioms countable_density
#print axioms two_model_with_density
end IndexedFactor
end InfinitaryCombinatorics.CountableSupport

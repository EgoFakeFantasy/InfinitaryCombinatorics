import PrefixContinuum
import YesMetaZFC.SetTheory.Card.PowerFunction

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate Bits_d / bits_m (w H p Y) in M :=
  ⟪∀ i, i ∈ Y ↔ i ∈ w ∧ entry_sat_l(i, p, H)⟫

variable (M : Structure.{u}) in
set_predicate Slot_d / slot_m (w H J E i a) in M :=
  ⟪∃ p ∈ E, ∃ Y, kpair_sat_l(a, p, Y) ∧ bits_sat_l(w, H, p, Y) ∧
    (∀ q, entry_sat_l(q, i, J) → Formula.satisfies_extensionalEq_iff_eq(q, p))⟫

variable (M : Structure.{u}) in
set_predicate ReadCode_d / readCode_m (w G X F) in M :=
  ⟪∀ i ∈ w, i ∈ X ↔ ∃ n ∈ w, ∃ a, entry_sat_l(n, a, F) ∧
    ∃ p ∈ G, ∃ Y, kpair_sat_l(a, p, Y) ∧ i ∈ Y⟫

/-- Countably many dense conditions, each paired with the real of
positive decisions at that condition. Unused slots repeat valid rows. -/
theorem encode {ω E P W A} (power : M.IsPowerSetOf P ω)
    (prod : M.IsCartesianProduct pairs W E P)
    (ne : ∃ p, M.mem p E) (H : M.Domain)
    (sub : M.MemberSubset A E) (size : M.CardinalLessOrEqual pairs A ω) :
    ∃ F, M.IsSetFunctionFromTo pairs F ω W ∧
      (∀ n a, Entry_d M n a F → ∃ p Y, KPair_d M a p Y ∧ Bits_d M ω H p Y) ∧
      ∀ p, M.mem p A → ∃ n a Y, M.mem n ω ∧ Entry_d M n a F ∧
        KPair_d M a p Y ∧ Bits_d M ω H p Y := by
  obtain_dep ⟨J, inj⟩ := size
  let ρ := ((((Definable.nilEnv ω).push ω).push H).push J).push E
  let φ : BinarySchema 4 := {
    code := closedₛ slot_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read n a : φ.denote ρ n a ↔ Slot_d M ω H J E n a :=
    readₛ slot_sat_l M Z.1 ((ρ.push n).push a) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := ω) (Y := W) (by
    intro n _
    have choose : ∃ p, M.mem p E ∧ ∀ q, Entry_d M q n J → q = p := by
      by_cases ex : ∃ p, Entry_d M p n J
      · obtain_dep ⟨p, pn⟩ := ex
        exact ⟨p, sub p (inj.1.input_mem_of_pairMember pn), fun q qn => inj.2 q p n qn pn⟩
      obtain_dep ⟨p, hp⟩ := ne
      exact ⟨p, hp, fun q qn => (ex ⟨q, qn⟩).elim⟩
    obtain_dep ⟨p, hp, only⟩ := choose
    let η := ((Definable.nilEnv H).push H).push p
    let ψ : UnarySchema 2 := { code := closedₛ entry_m .newest (.bound 1) (.bound 2) }
    have bit i : ψ.denote η i ↔ Entry_d M i p H :=
      readₛ entry_sat_l M Z.1 (η.push i) .newest (.bound 1) (.bound 2)
    obtain_dep ⟨Y, hy⟩ := ZF.separation_exists_d zf ψ η ω
    obtain_dep ⟨a, ha⟩ := (pairs).total p Y
    have yp := (power Y).mpr (fun i hi => ((hy i).mp hi).1)
    exact ⟨a, (prod a).mpr ⟨p, hp, Y, yp, ha⟩, (read n a).mpr
      ⟨p, hp, Y, ha, fun i => (hy i).trans (and_congr Iff.rfl (bit i)), only⟩⟩)
  refine ⟨F, fn, ?_, ?_⟩
  · intro n a na
    obtain_dep ⟨p, _, Y, py, bits, _⟩ := (read n a).mp (law n a na)
    exact ⟨p, Y, py, bits⟩
  intro p hp
  obtain_dep ⟨n, hn, pn⟩ := inj.1.2.2 p hp
  obtain_dep ⟨a, _, na⟩ := fn.2.2 n hn
  obtain_dep ⟨q, _, Y, qy, bits, only⟩ := (read n a).mp (law n a na)
  have eq := only p pn
  subst q
  exact ⟨n, a, Y, hn, na, qy, bits⟩

variable {ω D V b E : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

include Z in
theorem dense_hits (O : Cond_order_d M D V D) (gen : Generic_d M D V D U)
    (dense : ∀ p, M.mem p D → ∃ q, Below_d M D V D q p ∧ M.mem q E)
    {p} (hp : U p) : ∃ q, U q ∧ M.mem q E ∧ Below_d M D V D q p := by
  let ρ := ((Definable.nilEnv p).push V).push p
  let φ : UnarySchema 2 := { code := closedₛ entry_m .newest (.bound 1) (.bound 2) }
  have read q : φ.denote ρ q ↔ Entry_d M q p V :=
    readₛ entry_sat_l M Z.1 (ρ.push q) .newest (.bound 1) (.bound 2)
  obtain_dep ⟨Y, spec⟩ := ZF.separation_exists_d zf φ ρ E
  have dy : Dense_d M D V D (fun q => M.mem q Y) p := by
    intro r hr
    obtain_dep ⟨q, qr, hq⟩ := dense r hr.1
    exact ⟨q, qr, (spec q).mpr ⟨hq, (read q).mpr
      (O.trans q r p qr.1 hr.1 (gen.proper p hp).1 qr.2.2 hr.2.2)⟩⟩
  obtain_dep ⟨q, hq, qy⟩ := gen.meets p hp Y dy
  obtain ⟨qe, qp⟩ := (spec q).mp qy
  exact ⟨q, hq, qe, (gen.proper q hq).1, (gen.proper q hq).2, (read q).mp qp⟩

/-- Proper covering turns witnesses chosen in the extension into
a countable ground set of rows of the dense order. -/
theorem dense_code (hw : M.IsOmega ω) (O : Cond_order_d M D V D)
    (pr : Proper_d pairs ω D V D) (gen : Generic_d M D V D U) (hb : U b)
    (dense : ∀ p, M.mem p D → ∃ q, Below_d M D V D q p ∧ M.mem q E)
    {P W} (power : M.IsPowerSetOf P ω) (prod : M.IsCartesianProduct pairs W E P)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (inj : Function.Injective e) (nat : (later).IsOmega (e ω))
    {G : (later).Domain} (filter : ∀ y, y ∈ G ↔ ∃ p, U p ∧ e p = y)
    {X} (sub : (later).MemberSubset X (e ω)) :
    ∃ F, M.IsSetFunctionFromTo pairs F ω W ∧ ReadCode_d (later) (e ω) G X (e F) := by
  have base := (gen.proper b hb).1
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  obtain_dep ⟨t, _, val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := U) X
  obtain_dep ⟨H, table⟩ := decision_table Z D V b t ω
  obtain_dep ⟨Y, inter⟩ := KP.intersection_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) G (e E)
  have total : ∀ i, i ∈ X → ∃ y, y ∈ Y ∧ Entry_d (later) i y (e H) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := (full ω i).mp (sub i hi)
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf base k
    obtain_dep ⟨p, hp, h⟩ := (qval_mem_forcing_l O zf gen (chk k s cs) val).mpr hi
    obtain_dep ⟨q, hq, qe, qp⟩ := dense_hits Z O gen dense hp
    have force := (regular_mem_l O s t).1 p q (gen.proper p hp).1 qp h
    exact ⟨e q, (inter _).mpr ⟨(filter _).mpr ⟨q, hq, rfl⟩, (full E _).mpr ⟨q, qe, rfl⟩⟩,
      (edge _ _ _).mp ((table k q).mpr ⟨hk, qp.1, s, cs, force⟩)⟩
  obtain_dep ⟨B, inY, small, hits⟩ := countable_witnesses ez nat sub total
  have be : (later).MemberSubset B (e E) := fun i hi => ((inter i).mp (inY i hi)).2
  obtain_dep ⟨A, ae, count, cover⟩ := proper_set_cover_l O Z gen hw pr hb e chk be small
  obtain_dep ⟨q, _, qe⟩ := dense b base
  obtain_dep ⟨F, fn, rows, all⟩ := encode Z power prod ⟨q, qe⟩ H ae count
  refine ⟨F, fn, ?_⟩
  intro i hi
  obtain ⟨k, hk, rfl⟩ := (full ω i).mp hi
  constructor
  · intro h
    obtain_dep ⟨y, yb, ky⟩ := hits _ h
    have yg := ((inter y).mp (inY y yb)).1
    obtain ⟨p, hp, rfl⟩ := (full A y).mp (cover y yb)
    obtain_dep ⟨n, a, R, hn, na, pair, bits⟩ := all p hp
    have kr := (bits k).mpr ⟨hk, (edge k p H).mpr ky⟩
    exact ⟨e n, (full ω _).mpr ⟨n, hn, rfl⟩, e a, (edge _ _ _).mp na, e p, yg,
      e R, image_kpair_l e full pair, (image_member_l e inj full).mpr kr⟩
  · rintro ⟨v, _, u, vu, x, xg, T, pair, kt⟩
    obtain_dep ⟨n, a, na, rfl, rfl⟩ := (image_entries_l e full fn.1.1 _ _).mp vu
    obtain_dep ⟨p, R, code, bits⟩ := rows n a na
    obtain ⟨rfl, rfl⟩ := kpair_injective_l (later) (image_kpair_l e full code) pair
    obtain ⟨r, hr, eq⟩ := (filter _).mp xg
    have same := inj eq
    subst r
    have kp' := ((bits k).mp ((image_member_l e inj full).mp kt)).2
    obtain_dep ⟨_, _, s, cs, force⟩ := (table k p).mp kp'
    exact (qval_mem_forcing_l O zf gen (chk k s cs) val).mp ⟨p, hr, force⟩

/-- With a dense set of size at most the ground continuum, there are at
most continuum many ground sequences of pairs (condition, real). -/
theorem code_size {κ P W C} (hw : M.IsOmega ω)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf pairs κ P)
    (inf : M.IsInfiniteCardinal pairs ω κ) (size : M.CardinalLessOrEqual pairs E κ)
    (prod : M.IsCartesianProduct pairs W E P)
    (space : M.IsFunctionSpace pairs C ω W) : M.CardinalLessOrEqual pairs C κ := by
  obtain_dep ⟨g, kg⟩ := card.2
  obtain_dep ⟨h, hk⟩ := card.2.symm zf pairs
  obtain_dep ⟨f, wf⟩ := ZF.infinite_product_l pairs zf hw inf size ⟨h, hk.1⟩ prod
  obtain_dep ⟨i, wi⟩ := ZF.exists_compositionInjection zf pairs wf kg.1
  obtain_dep ⟨R, all⟩ := ZF.exists_functionSpace zf pairs ω P
  obtain_dep ⟨id, bij⟩ := ZF.exists_identityBijection zf pairs ω
  obtain_dep ⟨j, cj⟩ := ZF.exists_functionSpaceTransportInjection zf pairs space all bij wi
  have refl : M.CardinalLessOrEqual pairs ω ω := ⟨id, bij.1⟩
  obtain_dep ⟨k, rk⟩ := ZF.power_function_bound_l pairs zf hw
    ⟨ZF.omega_cardinal_l pairs zf hw, refl⟩ refl power all
  obtain_dep ⟨l, rl⟩ := ZF.exists_compositionInjection zf pairs rk hk.1
  exact ZF.exists_compositionInjection zf pairs cj rl

/-- Any ground bound for the space of countable codes gives
the corresponding bound for the new continuum. This separates
properness from the particular ground cardinal arithmetic. -/
theorem proper_continuum_of_codes {κ P} (hw : M.IsOmega ω)
    (power : M.IsPowerSetOf P ω)
    (codes : ∀ W C, M.IsCartesianProduct pairs W E P → M.IsFunctionSpace pairs C ω W →
      M.CardinalLessOrEqual pairs C κ)
    (dense : ∀ p, M.mem p D → ∃ q, Below_d M D V D q p ∧ M.mem q E)
    (O : Cond_order_d M D V D) (pr : Proper_d pairs ω D V D)
    (gen : Generic_d M D V D U) (hb : U b)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (inj : Function.Injective e) (nat : (later).IsOmega (e ω))
    {Q} (new : (later).IsPowerSetOf Q (e ω)) :
    (later).CardinalLessOrEqual (pairing ez) Q (e κ) := by
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs E P
  obtain_dep ⟨C, space⟩ := ZF.exists_functionSpace zf pairs ω W
  obtain_dep ⟨l, small⟩ := codes W C prod space
  obtain_dep ⟨τ, name⟩ := gname_exists_l zf (gen.proper b hb).1
  obtain_dep ⟨G, gv⟩ := name_value_l (R := V) (z := D) (U := U) name.1
  have filter := gname_value_l zf O gen name gv e chk
  let ρ := ((Definable.nilEnv G).push (e ω)).push G
  let φ : BinarySchema 2 := {
    code := closedₛ readCode_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read X F : φ.denote ρ X F ↔ ReadCode_d (later) (e ω) G X F :=
    readₛ readCode_sat_l (later) ez.1 ((ρ.push X).push F) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J, fn, law⟩ := ZFC.uniformize_formula_l (pairing ez) ez φ ρ (X := Q) (Y := e C) (by
    intro X hx
    obtain_dep ⟨F, hf, code⟩ := dense_code Z hw O pr gen hb dense power prod ez e chk full inj nat
      filter ((new X).mp hx)
    exact ⟨e F, (full C _).mpr ⟨F, (space F).mpr hf, rfl⟩, (read X _).mpr code⟩)
  have into : (later).IsSetInjectionFromTo (pairing ez) J Q (e C) := by
    refine ⟨fn, ?_⟩
    intro X Y F xf yf
    have xs := (new X).mp (fn.input_mem_of_pairMember xf)
    have ys := (new Y).mp (fn.input_mem_of_pairMember yf)
    have same i hi := (((read X F).mp (law X F xf)) i hi).trans
      (((read Y F).mp (law Y F yf)) i hi).symm
    exact ez.1.eq_of_same_members X Y (fun i =>
      ⟨fun ix => (same i (xs i ix)).mp ix, fun iy => (same i (ys i iy)).mpr iy⟩)
  exact ZF.exists_compositionInjection (ZFC.models_zf_l ez) (pairing ez) into
    (image_injection_l e inj full small)

/-- A proper forcing of density at most the old continuum cannot
raise the size of the continuum above that old ordinal. -/
theorem proper_continuum {κ P} (hw : M.IsOmega ω)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf pairs κ P)
    (inf : M.IsInfiniteCardinal pairs ω κ) (size : M.CardinalLessOrEqual pairs E κ)
    (dense : ∀ p, M.mem p D → ∃ q, Below_d M D V D q p ∧ M.mem q E)
    (O : Cond_order_d M D V D) (pr : Proper_d pairs ω D V D)
    (gen : Generic_d M D V D U) (hb : U b)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (inj : Function.Injective e) (nat : (later).IsOmega (e ω))
    {Q} (new : (later).IsPowerSetOf Q (e ω)) :
    (later).CardinalLessOrEqual (pairing ez) Q (e κ) := by
  exact proper_continuum_of_codes Z hw power (fun _ _ => code_size Z hw power card inf size)
    dense O pr gen hb ez e chk full inj nat new

end InfinitaryCombinatorics.CountableSupport

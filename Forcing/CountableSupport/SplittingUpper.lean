import CofinalBounds

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate Skip_d / skip_m (g x y) in M :=
  ⟪x ∈ y ∧ (∀ u, entry_sat_l(x, u, g) → u ∈ y ∧ (∀ v, entry_sat_l(u, v, g) → v ∈ y))⟫

variable (M : Structure.{u}) in
set_predicate Advance_d / advance_m (g i x y) in M :=
  ⟪i ∈ y ∧ skip_sat_l(g, x, y)⟫

variable (M : Structure.{u}) in
set_predicate Stripe_d / stripe_m (g S a) in M :=
  ⟪∃ i x u, entry_sat_l(i, x, S) ∧ entry_sat_l(x, u, g) ∧ x ∈ a ∧ a ∈ u⟫

variable (M : Structure.{u}) in
set_predicate Split_d / split_m (w Y X) in M :=
  ⟪∀ n ∈ w, (∃ a ∈ Y, n ∈ a ∧ a ∈ X) ∧ (∃ b ∈ Y, n ∈ b ∧ ¬ b ∈ X)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Cutter_d / cutter_m (w g X) in M using I :=
  ⟪X ⊆ w ∧ ∀ f Y, Formula.satisfies_isFunctionFromTo_iff(f, w, w) →
    strict_sat_l(w, f, g) → (∀ i v, entry_sat_l(i, v, f) → i ∈ v ∧ v ∈ Y) → split_sat_l(w, Y, X)⟫

variable {w g : M.Domain}

include Z in
theorem above_two (hw : M.IsOmega w) {x y} (hx : M.mem x w) (hy : M.mem y w) :
    ∃ m, M.mem m w ∧ M.mem x m ∧ M.mem y m := by
  rcases (hw.isOrdinal kp).wellOrder.linear.compare x hx y hy with eq | xy | yx
  · obtain_dep ⟨m, s, hm⟩ := hw.1.2 y hy
    exact ⟨m, hm, (s x).mpr (Or.inr eq), s.predecessor_mem⟩
  · obtain_dep ⟨m, s, hm⟩ := hw.1.2 y hy
    exact ⟨m, hm, (s x).mpr (Or.inl xy), s.predecessor_mem⟩
  · obtain_dep ⟨m, s, hm⟩ := hw.1.2 x hx
    exact ⟨m, hm, s.predecessor_mem, (s y).mpr (Or.inl yx)⟩

/-- Space the endpoints so that both g(x) and g(g(x)) are below the
next endpoint. No monotonicity is required of g. -/
theorem spaced (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs g w w) :
    ∃ S, M.IsSetFunctionFromTo pairs S w w ∧
      (∀ n, M.mem n w → ∃ i x, Entry_d M i x S ∧ M.mem n x) ∧
      ∀ i j x y, M.mem i j → Entry_d M i x S → Entry_d M j y S → Skip_d M g x y := by
  let ρ := (Definable.nilEnv g).push g
  let φ : UnarySchema (1+2) := {
    code := closedₛ advance_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i x y : φ.denote ((ρ.push i).push x) y ↔ Advance_d M g i x y :=
    readₛ advance_sat_l M Z.1 (((ρ.push i).push x).push y) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  have ord := hw.isOrdinal kp
  obtain_dep ⟨S, seq, _, next⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw ho (by
    intro i x hi hx
    obtain_dep ⟨u, hu, xu⟩ := fn.2.2 x hx
    obtain_dep ⟨v, hv, uv⟩ := fn.2.2 u hu
    obtain_dep ⟨a, ha, ia, xa⟩ := above_two Z hw hi hx
    obtain_dep ⟨b, hb, ub, vb⟩ := above_two Z hw hu hv
    obtain_dep ⟨y, hy, ay, by'⟩ := above_two Z hw ha hb
    have tr := (ord.mem hy).transitive
    refine ⟨y, hy, (read i x y).mpr ⟨tr a ay i ia, tr a ay x xa, ?_⟩⟩
    intro z xz
    have e := fn.1.2 x z u xz xu
    subst z
    exact ⟨tr b by' u ub, fun t ut => (fn.1.2 u t v ut uv).symm ▸ tr b by' v vb⟩)
  let ψ : BinarySchema 1 := { code := closedₛ skip_m (.bound 2) (.bound 1) .newest }
  have rel x y : ψ.denote ρ x y ↔ Skip_d M g x y :=
    readₛ skip_sat_l M Z.1 ((ρ.push x).push y) (.bound 2) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf ψ ρ hw seq (by
    intro x y z _ _ hz xy yz
    have tr := (ord.mem hz).transitive y ((rel y z).mp yz).1
    have h := (rel x y).mp xy
    exact (rel x z).mpr ⟨tr _ h.1, fun u xu =>
      ⟨tr _ (h.2 u xu).1, fun v uv => tr _ ((h.2 u xu).2 v uv)⟩⟩)
    (fun i j x y ij ix jy => (rel x y).mpr ((read i x y).mp (next i j x y ij ix jy)).2)
  refine ⟨S, seq, ?_, fun i j x y ij ix jy => (rel x y).mp (chain i j x y ij ix jy)⟩
  intro i hi
  obtain_dep ⟨j, ij, hj⟩ := hw.1.2 i hi
  obtain_dep ⟨x, _, ix⟩ := seq.2.2 i hi
  obtain_dep ⟨y, _, jy⟩ := seq.2.2 j hj
  exact ⟨j, y, jy, ((read i x y).mp (next i j x y ij ix jy)).1⟩

/-- The union of (x,g(x)) over the spaced endpoints splits Y whenever
g strictly dominates a function choosing a later point in Y. -/
theorem cutter (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs g w w) :
    ∃ X, Cutter_d pairs w g X := by
  obtain_dep ⟨S, seq, big, gap⟩ := spaced Z hw fn
  let ρ := ((Definable.nilEnv g).push g).push S
  let φ : UnarySchema 2 := { code := closedₛ stripe_m (.bound 2) (.bound 1) .newest }
  have read a : φ.denote ρ a ↔ Stripe_d M g S a :=
    readₛ stripe_sat_l M Z.1 (ρ.push a) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨X, mem⟩ := ZF.separation_exists_d zf φ ρ w
  refine ⟨X, fun a ha => ((mem a).mp ha).1, ?_⟩
  rintro f Y hf ⟨k, hk, lt⟩ hit n hn
  have ord := hw.isOrdinal kp
  obtain_dep ⟨m, hm, km, nm⟩ := above_two Z hw hk hn
  obtain_dep ⟨i, x, ix, mx⟩ := big m hm
  have hx := seq.output_mem_of_pairMember ix
  have kx := (ord.mem hx).transitive m mx k km
  have nx := (ord.mem hx).transitive m mx n nm
  obtain_dep ⟨u, hu, xu⟩ := fn.2.2 x hx
  obtain_dep ⟨v, hv, uv⟩ := fn.2.2 u hu
  obtain_dep ⟨a, ha, xa⟩ := hf.2.2 x hx
  obtain_dep ⟨b, hb, ub⟩ := hf.2.2 u hu
  obtain ⟨ax, ay⟩ := hit x a xa
  obtain ⟨bu, by'⟩ := hit u b ub
  have au := lt x hx kx a u xa xu
  have tu := (ord.mem hu).transitive
  have ux := tu a au x ax
  have bv := lt u hu (tu x ux k kx) b v ub uv
  have tb := (ord.mem hb).transitive
  refine ⟨⟨a, ay, (ord.mem ha).transitive x ax n nx,
    (mem a).mpr ⟨ha, (read a).mpr ⟨i, x, u, ix, xu, ax, au⟩⟩⟩,
    b, by', tb u bu n (tu x ux n nx), ?_⟩
  intro inside
  obtain_dep ⟨j, y, t, jy, yt, yb, bt⟩ := (read b).mp ((mem b).mp inside).2
  have no := KP.mem_irrefl_d kp b
  rcases ord.wellOrder.linear.compare i (seq.input_mem_of_pairMember ix)
      j (seq.input_mem_of_pairMember jy) with eq | ij | ji
  · have e := Z.1.eq_of_same_members i j eq
    subst j
    have ey := seq.1.2 i x y ix jy
    subst y
    exact no (tb u bu b ((fn.1.2 x t u yt xu) ▸ bt))
  · have vy := ((gap i j x y ij ix jy).2 u xu).2 v uv
    exact no (tb v (tb y yb v vy) b bv)
  · have tx := ((gap j i y x ji jy ix).2 t yt).1
    exact no (tb t (tb x (tb u bu x ux) t tx) b bt)

variable (M : Structure.{u}) in
set_predicate InfiniteReal_d / infiniteReal_m (w Y) in M :=
  ⟪Y ⊆ w ∧ (∀ n ∈ w, ∃ m ∈ Y, n ∈ m)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LaterPoint_d / laterPoint_m (w Y f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f, w, w) ∧
    (∀ i v, entry_sat_l(i, v, f) → i ∈ v ∧ v ∈ Y)⟫

theorem later_point {Y} (big : InfiniteReal_d M w Y) :
    ∃ f, LaterPoint_d pairs w Y f := by
  let ψ : BinarySchema 0 := { code := closedₛ .mem (.bound 1) .newest }
  have lt i v : ψ.denote (Definable.nilEnv Y) i v ↔ M.mem i v := by rfl
  obtain_dep ⟨f, ff, hit⟩ := ZFC.uniformize_formula_l pairs Z ψ (Definable.nilEnv Y)
    (X := w) (Y := Y) (by
      intro n hn
      obtain_dep ⟨m, hm, nm⟩ := big.2 n hn
      exact ⟨m, hm, (lt n m).mpr nm⟩)
  exact ⟨f, ff.mono_target_l pairs big.1,
    fun i v iv => ⟨(lt i v).mp (hit i v iv), ff.output_mem_of_pairMember iv⟩⟩

def SplittingFamily (N : Structure.{u}) (w D : N.Domain) : Prop :=
  (∀ X, N.mem X D → N.MemberSubset X w) ∧
    ∀ Y, N.MemberSubset Y w → (∀ n, N.mem n w → ∃ m, N.mem m Y ∧ N.mem n m) →
      ∃ X, N.mem X D ∧ Split_d N w Y X

theorem splitting_upper {ν} (hw : M.IsOmega w) (ord : M.IsOrdinal ν)
    (dom : CofinalBounds pairs w ν) :
    ∃ D, M.CardinalLessOrEqual pairs D ν ∧ SplittingFamily M w D := by
  obtain_dep ⟨B, size, family, all⟩ := dom
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet zf w
  let ρ := (Definable.nilEnv w).push w
  let φ : BinarySchema 1 := { code := closedₛ cutter_m (.bound 2) (.bound 1) .newest }
  have rel g X : φ.denote ρ g X ↔ Cutter_d pairs w g X :=
    readₛ cutter_sat_l pairs Z.1 ((ρ.push g).push X) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := B) (Y := P) (by
    intro g hg
    obtain_dep ⟨X, h⟩ := cutter Z hw (family g hg)
    exact ⟨X, (power X).mpr h.1, (rel g X).mpr h⟩)
  obtain_dep ⟨D, range⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  refine ⟨D, small_range Z ord size fn.1 fn.2.1 range, ?_, ?_⟩
  · intro X hx
    obtain_dep ⟨g, gx⟩ := (range X).mp hx
    exact ((rel g X).mp (law g X gx)).1
  intro Y sub big
  obtain_dep ⟨f, funw, hit⟩ := later_point Z (Y := Y) (w := w) ⟨sub, big⟩
  obtain_dep ⟨g, hg, gt⟩ := all f funw
  obtain_dep ⟨X, _, gx⟩ := fn.2.2 g hg
  exact ⟨X, (range X).mpr ⟨g, gx⟩, ((rel g X).mp (law g X gx)).2 f Y funw gt hit⟩

end InfinitaryCombinatorics.CountableSupport

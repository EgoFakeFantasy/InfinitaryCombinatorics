import MillerSplit
import SplitTransport
import PrefixContinuum

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller
open YesMetaZFC.SetTheory.Descriptive
variable {ω A T S : M.Domain}

variable {G : M.Domain → Prop}

theorem split_table (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) {N : Structure.{u}} (e : M.Domain → N.Domain)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {H} {Y : N.Domain} (big : InfiniteReal_d N (e ω) Y)
    (table : ∀ i, M.mem i ω → (N.mem (e i) Y ↔ ∃ p, G p ∧ Entry_d M i p H)) :
    ∃ X, M.MemberSubset X ω ∧ InfinitaryCombinatorics.CountableSupport.Split_d N (e ω) Y (e X) := by
  let η := (((Definable.nilEnv H).push ω).push A).push H
  let φ : UnarySchema 3 := { code := closedₛ resolved_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read q : φ.denote η q ↔ Resolved_d M ω A H q :=
    readₛ resolved_sat_l M Z.1 (η.push q) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q, gq, good⟩ := Mathias.meet Z gen φ η (by
    intro p hp
    obtain_dep ⟨q, hq, qp, h⟩ := resolve Z hw pos hp H
    exact ⟨q, hq, (pos.2.2.2 q p).mpr ⟨hq, hp, qp⟩, (read q).mpr h⟩)
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  rcases (read q).mp good with ⟨i, hi, no⟩ | ⟨X, sub, dense⟩
  · obtain_dep ⟨m, my, im⟩ := big.2 _ (mem.mpr hi)
    obtain ⟨a, ha, rfl⟩ := (full ω m).mp (big.1 _ my)
    obtain_dep ⟨p, gp, ap⟩ := (table a ha).mp my
    obtain_dep ⟨r, gr, rq, rp⟩ := gen.directed q p gq gp
    exact (no ⟨r, (gen.proper r gr).1, ((pos.2.2.2 r q).mp rq).2.2, a, ha, mem.mp im,
      p, (gen.proper p gp).1, ((pos.2.2.2 r p).mp rp).2.2, ap⟩).elim
  refine ⟨X, sub, fun n hn => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (full ω n).mp hn
  let ρ := (η.push X).push i
  let ψ : UnarySchema 5 := {
    code := closedₛ both_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have both Q : ψ.denote ρ Q ↔ Both_d M ω A H X i Q :=
    readₛ both_sat_l M Z.1 (ρ.push Q) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d zf ψ ρ A
  obtain_dep ⟨Q, gQ, qd⟩ := gen.meets q gq D (by
    intro r hr
    obtain_dep ⟨P, hp, pr, h⟩ := dense i hi r hr.1 ((pos.2.2.2 r q).mp hr.2.2).2.2
    exact ⟨P, ⟨hp, fun e => KP.mem_irrefl_d kp A (e ▸ hp),
      (pos.2.2.2 P r).mpr ⟨hp, hr.1, pr⟩⟩, (hd P).mpr ⟨hp, (both P).mpr h⟩⟩)
  have hit m (hm : M.mem m ω) (mark : Mark_d M A H m Q) : N.mem (e m) Y := by
    obtain_dep ⟨P, hp, qp, mp⟩ := mark
    exact (table m hm).mpr ⟨P, gen.upward Q P gQ hp
      ((pos.2.2.2 Q P).mpr ⟨(gen.proper Q gQ).1, hp, qp⟩), mp⟩
  obtain_dep ⟨⟨a, ha, ia, ax, ma⟩, b, hb, ib, bx, mb⟩ := (both Q).mp ((hd Q).mp qd).2
  exact ⟨⟨e a, hit a ha ma, mem.mpr ia, mem.mpr ax⟩,
    e b, hit b hb mb, mem.mpr ib, fun h => bx (mem.mp h)⟩

local_alias "later" => extension_l M zf A T A G

/-- One membership table works for all checked elements of the chosen
ground domain, including the pairs coding a graph. -/
theorem read_table (O : Cond_order_d M A T A) (gen : Generic_d M A T A G)
    (base : M.mem S A) (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M S a s → Qval_d M A T A G s (e a))
    (W : M.Domain) (Y : (later).Domain) :
    ∃ H, ∀ i, M.mem i W → (e i ∈ Y ↔ ∃ p, G p ∧ Entry_d M i p H) := by
  obtain_dep ⟨t, _, val⟩ := value_name_l (M := M) (B := A) (R := T) (z := A) (U := G) Y
  obtain_dep ⟨H, table⟩ := decision_table Z A T S t W
  have read i (hi : M.mem i W) : e i ∈ Y ↔ ∃ p, G p ∧ Entry_d M i p H := by
    constructor
    · intro h
      obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf base i
      obtain_dep ⟨p, gp, yes⟩ := (qval_mem_forcing_l O zf gen (checks i s cs) val).mpr h
      exact ⟨p, gp, (table i p).mpr ⟨hi, (gen.proper p gp).1, s, cs, yes⟩⟩
    rintro ⟨p, gp, ip⟩
    obtain_dep ⟨_, _, s, cs, yes⟩ := (table i p).mp ip
    exact (qval_mem_forcing_l O zf gen (checks i s cs) val).mp ⟨p, gp, yes⟩
  exact ⟨H, read⟩

/-- In a single Miller extension every infinite real is split by some
old set. The table is constructed from the name in the actual quotient. -/
theorem old_splitters (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) {P} (power : M.IsPowerSetOf P ω)
    (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M S a s → Qval_d M A T A G s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e) :
    SplittingFamily (later) (e ω) (e P) := by
  obtain ⟨pre, top⟩ := order_top Z hw pos
  have O : Cond_order_d M A T A := ⟨pre.1, pre.2, fun p _ pa =>
    (KP.mem_irrefl_d kp A ((pos.2.2.2 p A).mp pa).2.1).elim⟩
  constructor
  · intro X hx
    obtain ⟨x, h, rfl⟩ := (full P X).mp hx
    exact (subset_iff e inj full).mpr ((power x).mp h)
  intro Y sub big
  obtain_dep ⟨H, read⟩ := read_table Z O gen top.1 e checks ω Y
  obtain_dep ⟨X, xw, split⟩ := split_table Z hw pos gen e full inj (H := H) (Y := Y) ⟨sub, big⟩ read
  exact ⟨e X, (full P _).mpr ⟨X, (power X).mpr xw, rfl⟩, split⟩

/-- CH is used only to count the old splitters. The lower bound
diagonalizes inside the final quotient, including over new families. -/
theorem split_data (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) {κ P} (one : M.IsHartogsNumber pairs κ ω)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M S a s → Qval_d M A T A G s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧ (later).IsHartogsNumber (pairing ez) (e κ) (e ω) ∧
      SplittingFamily (later) (e ω) (e P) ∧
      LeastSize (pairing ez) (e κ) (SplittingFamily (later) (e ω)) := by
  obtain ⟨pre, top⟩ := order_top Z hw pos
  have O : Cond_order_d M A T A := ⟨pre.1, pre.2, fun p _ pa =>
    (KP.mem_irrefl_d kp A ((pos.2.2.2 p A).mp pa).2.1).elim⟩
  obtain_dep ⟨p, gp⟩ := gen.inhabited
  have base := gen.upward p S gp top.1 (top.2 p (gen.proper p gp).1)
  obtain_dep ⟨e, checks, full, inj⟩ := check_map_l O zf gen base
  have ez := preserves_zfc_l O Z gen
  have ze := ZFC.models_zf_l ez
  have nat := image_omega_l (hEN := ez.1) e inj full zf
    (internal_foundation_l O zf gen) hw (fun C => KP.difference_exists_d (ZF.modelsKP ze) C (e ω))
  have first := proper_omega_one_l O Z gen hw (proper Z hw pos) base e inj full checks one
  have split := old_splitters Z hw pos gen power e checks full inj
  obtain_dep ⟨g, hg⟩ := ch.2.symm zf pairs
  refine ⟨ez, e, checks, full, inj, nat, first, split, first.isCardinal ze (pairing ez),
    ⟨e P, ⟨e g, image_injection_l e inj full hg.1⟩, split⟩, ?_⟩
  rintro μ lt X ⟨f, hf⟩
  obtain_dep ⟨u, hu⟩ := (first.2 μ (first.1.mem lt)).mp lt
  exact (Mathias.countable_unsplit ez nat
    (ZF.exists_compositionInjection ze (pairing ez) hf hu)).not_splitting

theorem omega_one_split (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) {κ P} (one : M.IsHartogsNumber pairs κ ω)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M S a s → Qval_d M A T A G s (e a)) ∧
      (later).IsOmega (e ω) ∧ (later).IsHartogsNumber (pairing ez) (e κ) (e ω) ∧
      SplittingFamily (later) (e ω) (e P) ∧
      LeastSize (pairing ez) (e κ) (SplittingFamily (later) (e ω)) := by
  obtain_dep ⟨ez, e, chk, _, _, nat, first, split, least⟩ := split_data Z hw pos gen one power ch
  exact ⟨ez, e, chk, nat, first, split, least⟩

end Miller

end InfinitaryCombinatorics.CountableSupport

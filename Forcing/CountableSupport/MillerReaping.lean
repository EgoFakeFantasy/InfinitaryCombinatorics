import MillerHomogeneous
import MillerLimits
import MillerSplitter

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
local_alias "later" => extension_l M zf A T A G

variable (M : Structure.{u}) in
set_predicate HasColour_d / hasColour_m (ω A H q) in M :=
  ⟪∃ C X, (Formula.satisfies_extensionalEq_iff_eq(C, ω) ∨ Formula.satisfies_isEmpty_iff(C)) ∧
    homogeneous_sat_l(ω, A, H, C, X, q)⟫

variable (M : Structure.{u}) in
set_predicate FamilyColour_d / familyColour_m (ω A H D q) in M :=
  ⟪∃ C X, X ∈ D ∧ (Formula.satisfies_extensionalEq_iff_eq(C, ω) ∨ Formula.satisfies_isEmpty_iff(C)) ∧
    homogeneous_sat_l(ω, A, H, C, X, q)⟫

/-- Every new real is constant on some old infinite set. The same
old set works at all coordinates in the quotient. -/
theorem old_homogeneous_in {D} (pool : Reservoir pairs ω D) (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M S a s → Qval_d M A T A G s (e a))
    (Y : (later).Domain) :
    ∃ X, M.mem X D ∧
      ((∀ i, M.mem i X → e i ∈ Y) ∨ (∀ i, M.mem i X → ¬ e i ∈ Y)) := by
  obtain ⟨pre, top⟩ := order_top Z hw pos
  have O : Cond_order_d M A T A := ⟨pre.1, pre.2, fun p _ pa =>
    (KP.mem_irrefl_d kp A ((pos.2.2.2 p A).mp pa).2.1).elim⟩
  obtain_dep ⟨H, table⟩ := read_table Z O gen top.1 e checks ω Y
  let η := ((((Definable.nilEnv H).push ω).push A).push H).push D
  let φ : UnarySchema 4 := { code := closedₛ familyColour_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read q : φ.denote η q ↔ FamilyColour_d M ω A H D q :=
    readₛ familyColour_sat_l M Z.1 (η.push q) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q, gq, h⟩ := Mathias.meet Z gen φ η (by
    intro p hp
    obtain_dep ⟨q, hq, qp, colour⟩ := homogeneous_in Z pool hw pos hp H
    exact ⟨q, hq, (pos.2.2.2 q p).mpr ⟨hq, hp, qp⟩, (read q).mpr colour⟩)
  obtain_dep ⟨C, X, xd, mono, big, dense⟩ := (read q).mp h
  have hit i (hi : M.mem i X) : e i ∈ Y ↔ M.mem i C := by
    let ρ := ((((Definable.nilEnv A).push A).push H).push C).push i
    let ψ : UnarySchema 4 := { code := closedₛ colour_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have law Q : ψ.denote ρ Q ↔ Colour_d M A H C i Q :=
      readₛ colour_sat_l M Z.1 (ρ.push Q) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d zf ψ ρ A
    obtain_dep ⟨Q, gQ, qd⟩ := gen.meets q gq D (by
      intro r hr
      obtain_dep ⟨P, hp, pr, col⟩ := dense i hi r hr.1 ((pos.2.2.2 r q).mp hr.2.2).2.2
      exact ⟨P, ⟨hp, fun e => KP.mem_irrefl_d kp A (e ▸ hp),
        (pos.2.2.2 P r).mpr ⟨hp, hr.1, pr⟩⟩, (hd P).mpr ⟨hp, (law P).mpr col⟩⟩)
    have col := (law Q).mp ((hd Q).mp qd).2
    rw [table i (big.1 i hi)]
    constructor
    · rintro ⟨P, gp, ip⟩
      apply Classical.byContradiction
      intro no
      obtain_dep ⟨L, gl, lq, lp⟩ := gen.directed Q P gQ gp
      exact col.2 no L (gen.proper L gl).1 ((pos.2.2.2 L Q).mp lq).2.2
        ⟨P, (gen.proper P gp).1, ((pos.2.2.2 L P).mp lp).2.2, ip⟩
    intro yes
    obtain_dep ⟨P, hp, qp, ip⟩ := col.1 yes
    exact ⟨P, gen.upward Q P gQ hp ((pos.2.2.2 Q P).mpr ⟨(gen.proper Q gQ).1, hp, qp⟩), ip⟩
  refine ⟨X, xd, ?_⟩
  rcases mono with eq | empty
  · subst C
    exact Or.inl (fun i hi => (hit i hi).mpr (big.1 i hi))
  exact Or.inr (fun i hi h => empty i ((hit i hi).mp h))

theorem old_homogeneous (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M S a s → Qval_d M A T A G s (e a))
    (Y : (later).Domain) :
    ∃ X, InfiniteReal_d M ω X ∧
      ((∀ i, M.mem i X → e i ∈ Y) ∨ (∀ i, M.mem i X → ¬ e i ∈ Y)) := by
  obtain_dep ⟨W, power⟩ := ZF.exists_powerSet zf ω
  obtain_dep ⟨D, all, _⟩ := full_families Z hw power
  obtain_dep ⟨X, xd, mono⟩ := old_homogeneous_in Z (all_reservoirs Z hw all) hw pos gen e checks Y
  exact ⟨X, (all X).mp xd, mono⟩

theorem old_reaping (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M S a s → Qval_d M A T A G s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {R} (family : ∀ X, M.mem X R ↔ InfiniteReal_d M ω X) :
    ReapingFamily (later) (e ω) (e R) := by
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  constructor
  · intro x hx
    obtain ⟨X, hX, rfl⟩ := (full R x).mp hx
    exact (infinite_iff e inj full).mpr ((family X).mp hX)
  intro Y _
  obtain_dep ⟨X, big, mono⟩ := old_homogeneous Z hw pos gen e checks Y
  refine ⟨e X, mem.mpr ((family X).mpr big), fun split => ?_⟩
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨⟨a, ha, _, ay⟩, b, hb, _, by'⟩ := split _ (mem.mpr ho)
  obtain ⟨i, hi, rfl⟩ := (full X a).mp ha
  obtain ⟨j, hj, rfl⟩ := (full X b).mp hb
  exact mono.elim (fun yes => by' (yes j hj)) (fun no => no i hi ay)

/-- The three small values in the same single-step Miller extension.
Ground CH counts the old reals. Neither direction of splitting uses it. -/
theorem omega_one_bsr (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) {κ P} (one : M.IsHartogsNumber pairs κ ω)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M S a s → Qval_d M A T A G s (e a)) ∧
      (later).IsOmega (e ω) ∧ (later).IsHartogsNumber (pairing ez) (e κ) (e ω) ∧
      LeastSize (pairing ez) (e κ) (UnboundedFamily (pairing ez) (e ω)) ∧
      LeastSize (pairing ez) (e κ) (SplittingFamily (later) (e ω)) ∧
      LeastSize (pairing ez) (e κ) (ReapingFamily (later) (e ω)) := by
  obtain_dep ⟨ez, e, chk, full, inj, nat, first, split, _⟩ := split_data Z hw pos gen one power ch
  obtain_dep ⟨R, family, _⟩ := full_families Z hw power
  have reap := old_reaping Z hw pos gen e chk full inj family
  obtain_dep ⟨g, hg⟩ := ch.2.symm zf pairs
  have sub : M.MemberSubset R P := fun x hx => (power x).mpr ((family x).mp hx).1
  obtain_dep ⟨i, hi⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨l, hl⟩ := ZF.exists_compositionInjection zf pairs hi hg.1
  exact ⟨ez, e, chk, nat, first, small_bsr ez nat first ⟨e g, image_injection_l e inj full hg.1⟩
    split ⟨e l, image_injection_l e inj full hl⟩ reap⟩

end Miller

end InfinitaryCombinatorics.CountableSupport

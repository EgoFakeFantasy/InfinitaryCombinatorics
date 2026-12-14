import RowQuotient
import MillerBase

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {ω Q V H K : M.Domain}

/-- The two relations record positive and negative decisions. Membership
is hereditary only on Q. In applications Q may be a quotient. -/
structure Bits (M : Structure.{u}) (ω Q V H K : M.Domain) : Prop where
  refl : ∀ p, M.mem p Q → Entry_d M p p V
  trans : ∀ p q r, M.mem p Q → M.mem q Q → M.mem r Q →
    Entry_d M p q V → Entry_d M q r V → Entry_d M p r V
  down : ∀ p q, M.mem p Q → M.mem q Q → Entry_d M q p V → ∀ x,
    (Entry_d M x p H → Entry_d M x q H) ∧ (Entry_d M x p K → Entry_d M x q K)
  disjoint : ∀ p, M.mem p Q → ∀ x, Entry_d M x p H → ¬ Entry_d M x p K
  decide : ∀ p, M.mem p Q → ∀ x, M.mem x ω → ∃ q, M.mem q Q ∧
    Entry_d M q p V ∧ (Entry_d M x q H ∨ Entry_d M x q K)

variable (M : Structure.{u}) in
set_predicate Answer_d / answer_m (H K x q) in M :=
  ⟪entry_sat_l(x, q, H) ∨ entry_sat_l(x, q, K)⟫

variable (M : Structure.{u}) in
set_predicate Negative_d / negative_m (Q V H x p) in M :=
  ⟪∀ q ∈ Q, entry_sat_l(q, p, V) → ¬ entry_sat_l(x, q, H)⟫

/-- Two ground tables for a name, with the same semantics in every
generic accepting the common top. No assumption on the name's type. -/
theorem name_bits (O : Cond_order_d M Q V Q) (ω b t : M.Domain) :
    ∃ H K, Bits M ω Q V H K ∧ ∀ U, Generic_d M Q V Q U → U b →
      let E := extension_l M zf Q V Q U
      ∀ e : M.Domain → E.Domain, (∀ a s, Check_d M b a s → Qval_d M Q V Q U s (e a)) →
        ∀ Y, Qval_d M Q V Q U t Y → ∀ x, M.mem x ω →
          (e x ∈ Y ↔ ∃ p, U p ∧ Entry_d M x p H) ∧
          (¬ e x ∈ Y ↔ ∃ p, U p ∧ Entry_d M x p K) := by
  obtain_dep ⟨H, yes⟩ := decision_table Z Q V b t ω
  let η := (((Definable.nilEnv H).push Q).push V).push H
  let φ : BinarySchema 3 := {
    code := closedₛ negative_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨K, _, graph⟩ := name_rows_l M kp (ZF.separates_l zf) φ η Q ω
  have no x p : Entry_d M x p K ↔ M.mem x ω ∧ M.mem p Q ∧ Negative_d M Q V H x p :=
    (graph x p).trans (and_congr Iff.rfl (and_congr Iff.rfl (readₛ negative_sat_l M Z.1
      ((η.push x).push p) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)))
  have nz p (hp : M.mem p Q) : p ≠ Q := fun h => KP.mem_irrefl_d kp Q (h ▸ hp)
  have bits : Bits M ω Q V H K := by
    refine ⟨O.refl, O.trans, ?_, fun p hp x h g => ((no x p).mp g).2.2 p hp (O.refl p hp) h, ?_⟩
    · intro p q hp hq qp x
      constructor
      · intro h
        obtain_dep ⟨hx, _, s, cs, force⟩ := (yes x p).mp h
        exact (yes x q).mpr ⟨hx, hq, s, cs,
          (regular_mem_l O s t).1 p q hp ⟨hq, nz q hq, qp⟩ force⟩
      intro h
      obtain ⟨hx, _, off⟩ := (no x p).mp h
      exact (no x q).mpr ⟨hx, hq, fun r hr rq => off r hr (O.trans r q p hr hq hp rq qp)⟩
    intro p hp x hx
    by_cases h : ∃ q, M.mem q Q ∧ Entry_d M q p V ∧ Entry_d M x q H
    · obtain_dep ⟨q, hq, qp, onq⟩ := h
      exact ⟨q, hq, qp, .inl onq⟩
    exact ⟨p, hp, O.refl p hp, .inr ((no x p).mpr ⟨hx, hp, fun q hq qp onq => h ⟨q, hq, qp, onq⟩⟩)⟩
  refine ⟨H, K, bits, ?_⟩
  intro U gen gb E e chk Y val x hx
  obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf (gen.proper b gb).1 x
  have hit : e x ∈ Y ↔ ∃ p, U p ∧ Entry_d M x p H := by
    constructor
    · intro h
      obtain_dep ⟨p, gp, f⟩ := (qval_mem_forcing_l O zf gen (chk x s cs) val).mpr h
      exact ⟨p, gp, (yes x p).mpr ⟨hx, (gen.proper p gp).1, s, cs, f⟩⟩
    rintro ⟨p, gp, xp⟩
    obtain_dep ⟨_, _, r, cr, f⟩ := (yes x p).mp xp
    exact (qval_mem_forcing_l O zf gen (chk x r cr) val).mp ⟨p, gp, f⟩
  refine ⟨hit, ?_, ?_⟩
  · intro neg
    let ρ := (((Definable.nilEnv x).push H).push K).push x
    let ψ : UnarySchema 3 := { code := closedₛ answer_m (.bound 3) (.bound 2) (.bound 1) .newest }
    have read p : ψ.denote ρ p ↔ Answer_d M H K x p :=
      readₛ answer_sat_l M Z.1 (ρ.push p) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨p, gp, ans⟩ := generic_pick_l zf gen ⟨3, ψ, ρ, read⟩ gb (by
      intro r hr
      obtain_dep ⟨q, hq, qr, bit⟩ := bits.decide r hr.1 x hx
      exact ⟨q, ⟨hq, nz q hq, qr⟩, bit⟩)
    exact ⟨p, gp, ans.resolve_left (fun h => neg (hit.mpr ⟨p, gp, h⟩))⟩
  rintro ⟨p, gp, xp⟩ pos
  obtain_dep ⟨q, gq, xq⟩ := hit.mp pos
  obtain_dep ⟨r, gr, rp, rq⟩ := gen.directed p q gp gq
  have hr := (gen.proper r gr).1
  exact ((no x p).mp xp).2.2 r hr rp ((bits.down q r (gen.proper q gq).1 hr rq x).1 xq)

end RowQuotient

end InfinitaryCombinatorics.CountableSupport

import QuotientBits

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {α B R b D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

variable {ω H K : M.Domain}

theorem active_decision (row : Row_stage_d M α B R b) (L : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (gen : Generic_d M B R B U)
    (bits : Bits M ω D V H K) {p x} (hp : Active M B D V U p) (hx : M.mem x ω) :
    ∃ q, Active M B D V U q ∧ Entry_d M q p V ∧ Answer_d M H K x q := by
  let η := (((Definable.nilEnv x).push H).push K).push x
  let φ : UnarySchema 3 := { code := closedₛ answer_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨E, sep⟩ := ZF.separation_exists_d zf φ η D
  have law q : M.mem q E ↔ M.mem q D ∧ Answer_d M H K x q :=
    (sep q).trans (and_congr Iff.rfl (readₛ answer_sat_l M Z.1 (η.push q)
      (.bound 3) (.bound 2) (.bound 1) .newest))
  have nz r (h : M.mem r D) : r ≠ D := fun eq => KP.mem_irrefl_d kp D (eq ▸ h)
  have total : Dense_set_d M D V D E := by
    refine ⟨fun r h => ⟨((law r).mp h).1, nz r ((law r).mp h).1⟩, fun r hr _ => ?_⟩
    obtain_dep ⟨q, hq, qr, bit⟩ := bits.decide r hr x hx
    exact ⟨q, ⟨hq, nz q hq, qr⟩, (law q).mpr ⟨hq, bit⟩⟩
  obtain_dep ⟨q, active, qp, qe⟩ := dense Z row L link gen total hp
  exact ⟨q, active, qp, ((law q).mp qe).2⟩

/-- Restrict the original tables to the actual quotient. No choice of
new decision relations in successive extensions is needed. -/
theorem quotient_bits (row : Row_stage_d M α B R b) (L : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (bits : Bits M ω D V H K) :
    ∃ Q : (later).Domain, (∀ y, y ∈ Q ↔ ∃ p, Active M B D V U p ∧ e p = y) ∧
      Bits (later) (e ω) Q (e V) (e H) (e K) := by
  obtain_dep ⟨Q, active⟩ := carrier Z row gen e chk full inj D V
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) (extension_ext_l row.order zf gen)
  have pull {x y T} (h : Entry_d (later) x (e y) (e T)) : ∃ i, e i = x := by
    obtain_dep ⟨t, pair, ht⟩ := h
    obtain ⟨r, _, rfl⟩ := (full T t).mp ht
    obtain_dep ⟨s, rs, xs⟩ := (kpair_union_l (later) pair x).mpr (.inl rfl)
    obtain ⟨a, _, rfl⟩ := (full r s).mp rs
    obtain ⟨i, _, eq⟩ := (full a x).mp xs
    exact ⟨i, eq⟩
  refine ⟨Q, active, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := (active y).mp hy
    exact (edge p p V).mp (bits.refl p hp.1)
  · intro x y z hx hy hz xy yz
    obtain ⟨p, hp, rfl⟩ := (active x).mp hx
    obtain ⟨q, hq, rfl⟩ := (active y).mp hy
    obtain ⟨r, hr, rfl⟩ := (active z).mp hz
    exact (edge p r V).mp (bits.trans p q r hp.1 hq.1 hr.1
      ((edge p q V).mpr xy) ((edge q r V).mpr yz))
  · intro y z hy hz zy x
    obtain ⟨p, hp, rfl⟩ := (active y).mp hy
    obtain ⟨q, hq, rfl⟩ := (active z).mp hz
    have down := bits.down p q hp.1 hq.1 ((edge q p V).mpr zy)
    constructor
    · intro yes
      obtain ⟨i, rfl⟩ := pull yes
      exact (edge i q H).mp ((down i).1 ((edge i p H).mpr yes))
    intro no
    obtain ⟨i, rfl⟩ := pull no
    exact (edge i q K).mp ((down i).2 ((edge i p K).mpr no))
  · intro y hy x yes no
    obtain ⟨p, hp, rfl⟩ := (active y).mp hy
    obtain ⟨i, rfl⟩ := pull yes
    exact bits.disjoint p hp.1 i ((edge i p H).mpr yes) ((edge i p K).mpr no)
  intro y hy x hx
  obtain ⟨p, hp, rfl⟩ := (active y).mp hy
  obtain ⟨i, hi, rfl⟩ := (full ω x).mp hx
  obtain_dep ⟨q, hq, qp, answer⟩ := active_decision Z row L link gen bits hp hi
  exact ⟨e q, (active _).mpr ⟨q, hq, rfl⟩, (edge q p V).mp qp,
    answer.imp (edge i q H).mp (edge i q K).mp⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport

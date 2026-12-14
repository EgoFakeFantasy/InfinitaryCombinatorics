import QuotientApproximation
import MillerPPoint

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

/-- Every finite initial segment can be realized in this quotient.
The condition may depend on the length. -/
def Possible (M : Structure.{u}) (ω B D V H p X : M.Domain) (U : M.Domain → Prop) : Prop :=
  ∀ n, M.mem n ω → ∃ q, Active M B D V U q ∧ Entry_d M q p V ∧
    ∀ i, M.mem i n → M.mem i X → Entry_d M i q H

theorem reflect_possible (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {Q : (later).Domain} (active : ∀ y, y ∈ Q ↔ ∃ p, Active M B D V U p ∧ e p = y)
    {p X} : Possible_d (later) (e ω) Q (e V) (e H) (e p) (e X) ↔
      Possible M ω B D V H p X U := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) (extension_ext_l row.order zf gen)
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  constructor
  · intro h n hn
    obtain_dep ⟨y, hy, yp, yes⟩ := h _ (mem.mpr hn)
    obtain ⟨q, hq, rfl⟩ := (active y).mp hy
    exact ⟨q, hq, (edge q p V).mpr yp, fun i hi ix =>
      (edge i q H).mpr (yes _ (mem.mpr hi) (mem.mpr ix))⟩
  intro h y hy
  obtain ⟨n, hn, rfl⟩ := (full ω y).mp hy
  obtain_dep ⟨q, hq, qp, yes⟩ := h n hn
  refine ⟨e q, (active _).mpr ⟨q, hq, rfl⟩, (edge q p V).mp qp, fun x hx xx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (full n x).mp hx
  exact (edge i q H).mp (yes i hi (mem.mp xx))

theorem alternative (hw : M.IsOmega ω)
    (row : Row_stage_d M α B R b) (L : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (gen : Generic_d M B R B U)
    (bits : Bits M ω D V H K) {A p}
    (kept : Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω A b B R U)
    (hp : Active M B D V U p) :
    ∃ X, M.mem X A ∧ (Possible M ω B D V H p X U ∨ Possible M ω B D V K p X U) := by
  obtain_dep ⟨ez, j, check, good⟩ := kept
  obtain_dep ⟨r, gr⟩ := gen.inhabited
  have gb := gen.upward r b gr row.base (row.top r (gen.proper r gr).1)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen gb
  have eq : j = e := by
    funext a
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf row.base a
    exact qval_unique_l (check a s cs) (chk a s cs)
  subst j
  obtain_dep ⟨Q, active, restricted⟩ := quotient_bits Z row L link gen e chk full inj bits
  have nat := image_omega_l (hEN := ez.1) e inj full zf (internal_foundation_l row.order zf gen)
    hw (fun W => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) W (e ω))
  obtain_dep ⟨Y, ya, side⟩ := possible_side ez nat restricted good
    ((active _).mpr ⟨p, hp, rfl⟩)
  obtain ⟨X, xa, rfl⟩ := (full A Y).mp ya
  exact ⟨X, xa, side.imp (reflect_possible Z row gen e full inj active).mp
    (reflect_possible Z row gen e full inj active).mp⟩

/-- Blass–Shelah 4.3, the switch to the complement. A failed positive
request at p rules out the positive alternative in *every* later
quotient extending the prefix generic, below every stronger condition.
Only inclusion of the prefix posets and coherence of the filters enter. -/
theorem switch_side {C A p} {G : M.Domain → Prop}
    (hw : M.IsOmega ω) (row : Row_stage_d M α B R b) (L : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (gen : Generic_d M B R B U)
    (bits : Bits M ω D V H K)
    (kept : Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b B R U)
    (inc : M.MemberSubset C B) (coherent : ∀ a, M.mem a C → U a → G a)
    (hp : M.mem p D) (fail : ∀ X, M.mem X A → ¬ Possible M ω C D V H p X G)
    {r} (hr : Active M B D V U r) (rp : Entry_d M r p V) :
    ∃ X, M.mem X A ∧ Possible M ω B D V K r X U := by
  obtain_dep ⟨X, xa, side⟩ := alternative Z hw row L link gen bits kept hr
  refine ⟨X, xa, side.resolve_left ?_⟩
  intro yes
  apply fail X xa
  intro n hn
  obtain_dep ⟨q, hq, qr, hit⟩ := yes n hn
  exact ⟨q, ⟨hq.1, fun a ha qa => coherent a ha (hq.2 a (inc a ha) qa)⟩,
    L.trans q r p hq.1 hr.1 hp qr rp, hit⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport

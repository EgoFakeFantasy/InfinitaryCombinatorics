import QuotientAdvance
import YesMetaZFC.Model.Forcing.Extension.Generic

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.Model.Forcing

variable {α B R b D V : M.Domain} {U : M.Domain → Prop}

variable (M : Structure.{u}) in
set_predicate MeetOrAvoid_d / meetOrAvoid_m (D V E p) in M :=
  ⟪p ∈ E ∨ ∀ q ∈ D, entry_sat_l(q, p, V) → ¬ q ∈ E⟫

theorem meet_or_avoid (row : Row_stage_d M α B R b) (L : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (gen : Generic_d M B R B U)
    (E : M.Domain) {p} (hp : Active M B D V U p) :
    ∃ s, Active M B D V U s ∧ Entry_d M s p V ∧ MeetOrAvoid_d M D V E s := by
  let η := (((Definable.nilEnv D).push D).push V).push E
  let φ : UnarySchema 3 := {
    code := closedₛ meetOrAvoid_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨Y, sep⟩ := ZF.separation_exists_d zf φ η D
  have law r : M.mem r Y ↔ M.mem r D ∧ MeetOrAvoid_d M D V E r :=
    (sep r).trans (and_congr Iff.rfl (readₛ meetOrAvoid_sat_l M Z.1 (η.push r)
      (.bound 3) (.bound 2) (.bound 1) .newest))
  have nz r (h : M.mem r D) : r ≠ D := fun eq => KP.mem_irrefl_d kp D (eq ▸ h)
  have total : Dense_set_d M D V D Y := by
    refine ⟨fun r h => ⟨((law r).mp h).1, nz r ((law r).mp h).1⟩, fun r hr _ => ?_⟩
    by_cases hit : ∃ q, M.mem q D ∧ Entry_d M q r V ∧ M.mem q E
    · obtain_dep ⟨q, hq, qr, qe⟩ := hit
      exact ⟨q, ⟨hq, nz q hq, qr⟩, (law q).mpr ⟨hq, Or.inl qe⟩⟩
    exact ⟨r, ⟨hr, nz r hr, L.refl r hr⟩, (law r).mpr
      ⟨hr, Or.inr fun q hq qr qe => hit ⟨q, hq, qr, qe⟩⟩⟩
  obtain_dep ⟨s, hs, sp, sy⟩ := dense Z row L link gen total hp
  exact ⟨s, hs, sp, ((law s).mp sy).2⟩

/-- Extend through a prescribed active condition. Only the enumeration
of dense requirements uses external countability. The filters and
all forcing statements use the model's own orders and names. -/
theorem extend (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (L : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (gen : Generic_d M B R B U)
    {p} (hp : Active M B D V U p) :
    ∃ G, Generic_d M D V D G ∧ G p ∧ ∀ x, G x → Active M B D V U x := by
  let P := {x : M.Domain // Active M B D V U x}
  let Q : PO_pre P := {
    le := fun x y => Entry_d M x.val y.val V
    le_refl := fun x => L.refl x.val x.property.1
    le_trans := fun {x y z} => L.trans x.val y.val z.val x.property.1 y.property.1 z.property.1 }
  let E (n : Nat) (x : P) := MeetOrAvoid_d M D V (enum n) x.val
  have total n : Q.Dense_l (E n) := by
    intro x
    obtain_dep ⟨s, hs, sx, hit⟩ := meet_or_avoid Z row L link gen (enum n) x.property
    exact ⟨⟨s, hs⟩, sx, hit⟩
  obtain_dep ⟨F, fp, meets⟩ := generic_countable_l Q E total (⟨p, hp⟩ : P)
  let G x := ∃ y : P, F.mem y ∧ y.val = x
  have active x (h : G x) : Active M B D V U x := by
    obtain ⟨y, _, rfl⟩ := h
    exact y.property
  have gp : G p := ⟨⟨p, hp⟩, fp, rfl⟩
  refine ⟨G, ⟨fun x h => ⟨(active x h).1, fun eq => KP.mem_irrefl_d kp D
    (eq ▸ (active x h).1)⟩, ⟨p, gp⟩, ?_, ?_, ?_⟩, gp, active⟩
  · rintro _ y ⟨x, fx, rfl⟩ hy xy
    have act : Active M B D V U y := ⟨hy, fun a ha ya =>
      x.property.2 a ha (L.trans x.val y a x.property.1 hy (link.mem a ha) xy ya)⟩
    exact ⟨⟨y, act⟩, F.upward fx xy, rfl⟩
  · rintro _ _ ⟨x, fx, rfl⟩ ⟨y, fy, rfl⟩
    obtain_dep ⟨s, fs, sx, sy⟩ := F.directed fx fy
    exact ⟨s.val, ⟨s, fs, rfl⟩, sx, sy⟩
  rintro _ ⟨x, fx, rfl⟩ A hd
  obtain ⟨n, rfl⟩ := onto A
  obtain_dep ⟨y, fy, h⟩ := meets n
  rcases h with hit | avoid
  · exact ⟨y.val, ⟨y, fy, rfl⟩, hit⟩
  obtain_dep ⟨s, _, sx, sy⟩ := F.directed fx fy
  obtain_dep ⟨r, hr, hit⟩ := hd s.val
    ⟨s.property.1, fun eq => KP.mem_irrefl_d kp D (show M.mem D D from Eq.mp (congrArg (fun u => M.mem u D) eq) s.property.1), sx⟩
  exact (avoid r hr.1 (L.trans r s.val y.val hr.1 s.property.1 y.property.1 hr.2.2 sy) hit).elim

end RowQuotient

end InfinitaryCombinatorics.CountableSupport

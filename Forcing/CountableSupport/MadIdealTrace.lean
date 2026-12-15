import MadIdealRows

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mad

open RowQuotient

variable {w A B X : M.Domain}

theorem member_small (hw : M.IsOmega w) (mad : MadFamily_d pairs w A)
    (xa : M.mem X A) : IdealSmall_d pairs w A X := by
  obtain_dep ⟨k, L, hk, xl, sub, size⟩ := avoid_one Z hw xa
  exact ⟨(mad.2.1 X xa).1, L, sub, ⟨k, hk, size⟩, k, hk, fun m hm _ => ⟨X, xl, hm⟩⟩

theorem tight_of_one_hit (hw : M.IsOmega w) (mad : MadFamily_d pairs w A)
    (hit : OneHit_d pairs w A) : Tight_d pairs w A := by
  intro R pos
  obtain_dep ⟨x, hx, good⟩ := hit R pos
  exact ⟨x, member_small Z hw mad hx, good⟩

/-- The *ideal*, which need not be almost disjoint, has OneHit.
This uses only the inclusion A ⊆ B in the direction from positivity over
B to positivity over A. -/
theorem ideal_diagonalization (hw : M.IsOmega w) (mad : MadFamily_d pairs w A)
    (tight : Tight_d pairs w A) :
    ∃ B, (∀ x, M.mem x B ↔ IdealSmall_d pairs w A x) ∧ OneHit_d pairs w B := by
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet zf w
  let η := ((Definable.nilEnv w).push w).push A
  let φ : UnarySchema 2 := { code := closedₛ idealSmall_m (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨B, cut⟩ := ZF.separation_exists_d zf φ η P
  have model x : M.mem x B ↔ IdealSmall_d pairs w A x := by
    have law : φ.denote η x ↔ IdealSmall_d pairs w A x :=
      readₛ idealSmall_sat_l pairs Z.1 (η.push x) (.bound 2) (.bound 1) .newest
    exact ⟨fun h => law.mp ((cut x).mp h).2,
      fun h => (cut x).mpr ⟨(power x).mpr h.1, law.mpr h⟩⟩
  refine ⟨B, model, fun R pos => ?_⟩
  obtain_dep ⟨x, small, good⟩ := tight R (fun j hj i hi k hk L sub size =>
    pos j hj i hi k hk L (fun y hy => (model y).mpr (member_small Z hw mad (sub y hy))) size)
  exact ⟨x, (model x).mpr small, good⟩

/-- A checked ideal member is still small. The checked ideal need
not contain all the new small sets. -/
theorem small_checked {N : Structure.{u}} (nz : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (old : IdealSmall_d pairs w A X) : IdealSmall_d (pairing nz) (e w) (e A) (e X) := by
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  obtain_dep ⟨sub, L, la, ⟨k, hk, f, hf⟩, t, ht, cover⟩ := old
  refine ⟨(subset_iff e inj full).mpr sub, e L, (subset_iff e inj full).mpr la,
    ⟨e k, mem.mpr hk, e f, image_injection_l e inj full hf⟩, e t, mem.mpr ht, ?_⟩
  intro y hy ty
  obtain_dep ⟨m, mx, rfl⟩ := (full X y).mp hy
  obtain_dep ⟨a, ha, ma⟩ := cover m mx (mem.mp ty)
  exact ⟨e a, mem.mpr ha, mem.mpr ma⟩

/-- A family B of ideal members with OneHit suffices both for tightness
and for maximality of A. No assumption that B contains the full ideal. -/
theorem tight_and_maximal (hw : M.IsOmega w)
    (small : ∀ X, M.mem X B → IdealSmall_d pairs w A X) (hit : OneHit_d pairs w B) :
    Tight_d pairs w A ∧ ∀ Y, InfiniteReal_d M w Y → ∃ a, M.mem a A ∧ MeetsInf_d M w Y a := by
  constructor
  · intro R pos
    obtain_dep ⟨x, hx, good⟩ := hit R (positive_over_small Z hw small pos)
    exact ⟨x, small x hx, good⟩
  intro Y big
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨X, hx, overlap⟩ := maximal_of_one_hit Z hw hit big
  obtain_dep ⟨_, L, la, ⟨k, hk, size⟩, t, ht, cover⟩ := small X hx
  obtain_dep ⟨s, hs, cut⟩ := finite_cut Z hw big.1 hk size
    (fun a h high => no ⟨a, la a h, high⟩)
  have bad m (ym : M.mem m Y) (mx : M.mem m X) (sm : M.mem s m) (tm : M.mem t m) : False := by
    obtain_dep ⟨a, ha, ma⟩ := cover m mx tm
    exact cut m ym sm a ha ma
  have ord := hw.isOrdinal kp
  rcases ord.wellOrder.linear.compare t ht s hs with eq | ts | st
  · obtain_dep ⟨m, ym, mx, sm⟩ := overlap s hs
    exact bad m ym mx sm ((Z.1.eq_of_same_members t s eq).symm ▸ sm)
  · obtain_dep ⟨m, ym, mx, sm⟩ := overlap s hs
    exact bad m ym mx sm ((ord.mem (big.1 m ym)).transitive s sm t ts)
  obtain_dep ⟨m, ym, mx, tm⟩ := overlap t ht
  exact bad m ym mx ((ord.mem (big.1 m ym)).transitive t tm s st) tm

end Mad

end InfinitaryCombinatorics.CountableSupport

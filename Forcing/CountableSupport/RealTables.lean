import Intermediate
import CanonicalNames

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

/- All the parameters here are sets of the *final* extension. C is
the image of the ground set of tables, not the full new power set. -/
variable (M : Structure.{u}) in
set_predicate AtStage_d / atStage_m (W F C G X α) in M :=
  ⟪∃ B, entry_sat_l(α, B, F) ∧ ∃ H ∈ C,
    (∀ i ∈ W, i ∈ X ↔ ∃ p ∈ G, p ∈ B ∧ entry_sat_l(i, p, H))⟫

variable (M : Structure.{u}) in
set_predicate Line_d / line_m (W b H s p) in M :=
  ⟪∃ i ∈ W, check_sat_l(b, i, s) ∧ entry_sat_l(i, p, H)⟫

variable {B R D V b : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Any old table over the conditions of a prefix gives an actual name
over that prefix. The generic used to evaluate it is the final one. -/
theorem table_name (O : Cond_order_d M D V D) (gen : Generic_d M D V D U)
    {α} (link : Row_link_d pairs α B R D V) (base : M.mem b B)
    (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    {W H} {X : (later).Domain} (sub : (later).MemberSubset X (e W))
    (decode : ∀ i, M.mem i W → (e i ∈ X ↔ ∃ p, U p ∧ M.mem p B ∧ Entry_d M i p H)) :
    ∃ r, Name_d M B r ∧ Qval_d M D V D U r X := by
  let ρ := (((Definable.nilEnv W).push W).push b).push H
  let φ : BinarySchema 3 := {
    code := closedₛ line_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read s p : φ.denote ρ s p ↔ Line_d M W b H s p :=
    readₛ line_sat_l M Z.1 ((ρ.push s).push p) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨S, hs, names⟩ := check_image_l zf base W
  obtain_dep ⟨r, nr, _, graph⟩ := name_comp_l M zf φ ρ B S names
  obtain_dep ⟨Y, val⟩ := name_value_l (R := V) (z := D) (U := U) (row_name_l link nr)
  have eq : Y = X := by
    apply (extension_ext_l O zf gen).eq_of_same_members
    intro y
    refine (qval_mem_l O zf gen (y := y) val).trans ?_
    constructor
    · rintro ⟨s, p, edge, up, sy⟩
      obtain_dep ⟨_, pb, line⟩ := (graph s p).mp edge
      obtain_dep ⟨i, hi, chk, ip⟩ := (read s p).mp line
      exact qval_unique_l (checks i s chk) sy ▸ (decode i hi).mpr ⟨p, up, pb, ip⟩
    · intro hy
      obtain ⟨i, hi, rfl⟩ := (full W y).mp (sub y hy)
      obtain_dep ⟨p, up, pb, ip⟩ := (decode i hi).mp hy
      obtain_dep ⟨s, chk, _⟩ := zf_check_l M zf base i
      exact ⟨s, p, (graph s p).mpr ⟨(hs s).mpr ⟨i, hi, chk⟩, pb, (read s p).mpr
        ⟨i, hi, chk, ip⟩⟩, up, checks i s chk⟩
  exact ⟨r, nr, eq ▸ val⟩

/-- Atomic truth in the earlier quotient gives a table for *any*
prefix name, even if the name is not hereditarily small. -/
theorem name_table (O : Cond_order_d M B R B)
    {α} (link : Row_link_d pairs α B R D V) (base : M.mem b B)
    (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    {j} (map : PrefixMap Z B R D V U j) {W P} (prod : M.IsCartesianProduct pairs P W D)
    {r} (nr : Name_d M B r) {X : (later).Domain} (val : Qval_d M D V D U r X) :
    ∃ H, M.MemberSubset H P ∧
      ∀ i, M.mem i W → (e i ∈ X ↔ ∃ p, U p ∧ M.mem p B ∧ Entry_d M i p H) := by
  obtain_dep ⟨H₀, table⟩ := decision_table Z B R b r W
  let ρ := (Definable.nilEnv B).push H₀
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have read i p : φ.denote ρ i p ↔ Entry_d M i p H₀ :=
    readₛ entry_sat_l M Z.1 ((ρ.push i).push p) (.bound 1) .newest (.bound 2)
  obtain_dep ⟨H, bounded, edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ ρ B W
  obtain_dep ⟨Y, vy⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ U p) nr
  have eq := qval_unique_l (map.names Y r vy) val
  subst X
  refine ⟨H, ?_, ?_⟩
  · intro x hx
    obtain_dep ⟨i, p, hi, pb, pair, _⟩ := (bounded x).mp hx
    exact (prod x).mpr ⟨i, hi, p, link.mem p pb, pair⟩
  intro i hi
  have truth s (chk : Check_d M b i s) :
      e i ∈ j Y ↔ ∃ p, (M.mem p B ∧ U p) ∧ Mem_force_d M B R B p s r := by
    obtain_dep ⟨t, _, nt, unique⟩ := zf_check_l M zf base i
    have same := unique s chk
    subst t
    obtain_dep ⟨x, vx⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ U p) nt
    rw [← qval_unique_l (map.names x s vx) (checks i s chk)]
    exact (image_member_l j map.injective map.full).trans (qval_mem_forcing_l O zf map.generic vx vy).symm
  constructor
  · intro h
    obtain_dep ⟨s, chk, _⟩ := zf_check_l M zf base i
    obtain_dep ⟨p, ⟨pb, up⟩, force⟩ := (truth s chk).mp h
    exact ⟨p, up, pb, (edge i p).mpr ⟨hi, pb, (read i p).mpr ((table i p).mpr ⟨hi, pb, s, chk, force⟩)⟩⟩
  · rintro ⟨p, up, pb, ip⟩
    obtain_dep ⟨_, _, s, chk, force⟩ := (table i p).mp ((read i p).mp ((edge i p).mp ip).2.2)
    exact (truth s chk).mpr ⟨p, ⟨pb, up⟩, force⟩

variable {δ F K γ : M.Domain}

/-- Codes for membership in earlier extensions use a single fixed pool
of old tables and the one final generic filter. No satisfaction predicate
for the ground or for intermediate extensions is needed. -/
theorem stage_formula (sys : Row_system_d pairs δ F K b) (ord : M.IsOrdinal γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (inj : Function.Injective e) (W : M.Domain) :
    ∃ C G, ∀ α B R, M.mem α γ → Entry_d M α B F → Entry_d M α R K →
      ∀ X, (later).MemberSubset X (e W) →
        (AtStage_d (later) (e W) (e F) C G X (e α) ↔
          ∃ r, Name_d M B r ∧ Qval_d M D V D U r X) := by
  have last := sys.stages γ D V hd hv
  obtain_dep ⟨P, prod⟩ := ZF.exists_cartesianProduct zf pairs W D
  obtain_dep ⟨C, power⟩ := ZF.exists_powerSet zf P
  obtain_dep ⟨τ, name⟩ := gname_exists_l zf last.base
  obtain_dep ⟨G, gv⟩ := name_value_l (R := V) (z := D) (U := U) name.1
  have filter := gname_value_l zf last.order gen name gv e checks
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) (extension_ext_l last.order zf gen)
  refine ⟨e C, G, ?_⟩
  intro α B R ha hb hr X sub
  have earlier := sys.stages α B R hb hr
  have link := sys.links α γ B R D V hb hr hd hv (ord.transitive.memberSubset ha)
  have reflect i H : (∃ y, y ∈ G ∧ y ∈ e B ∧ Entry_d (later) (e i) y (e H)) ↔
      ∃ p, U p ∧ M.mem p B ∧ Entry_d M i p H := by
    constructor
    · rintro ⟨y, yg, yb, entry⟩
      obtain ⟨p, up, rfl⟩ := (filter y).mp yg
      exact ⟨p, up, (image_member_l e inj full).mp yb, (edge i p H).mpr entry⟩
    · rintro ⟨p, up, pb, entry⟩
      exact ⟨e p, (filter _).mpr ⟨p, up, rfl⟩, (image_member_l e inj full).mpr pb,
        (edge i p H).mp entry⟩
  constructor
  · rintro ⟨Y, ay, H', hc, read⟩
    obtain_dep ⟨a, B', ab, ea, eb⟩ := (image_entries_l e full sys.conditions.2.1.1 _ _).mp ay
    have same := inj ea
    subst a
    have eq := sys.conditions.2.1.2 α B' B ab hb
    subst B' Y
    obtain ⟨H, _, rfl⟩ := (full C H').mp hc
    exact table_name Z last.order gen link earlier.base e checks full (H := H) sub
      (fun i hi => (read _ ((full W _).mpr ⟨i, hi, rfl⟩)).trans (reflect i H))
  · rintro ⟨r, nr, val⟩
    obtain_dep ⟨j, map⟩ := prefix_model Z earlier.order last.order link gen
    obtain_dep ⟨H, small, read⟩ := name_table Z earlier.order link earlier.base e checks map prod nr val
    refine ⟨e B, (edge α B F).mp hb, e H, (full C _).mpr ⟨H, (power H).mpr small, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := (full W x).mp hx
    exact (read i hi).trans (reflect i H).symm

end InfinitaryCombinatorics.CountableSupport

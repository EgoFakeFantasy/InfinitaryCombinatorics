import SupportBound
import RealTrace

/-! Reading a real at an earlier stage, inside YesMetaZFC's name quotient.
The new name may depend on the generic. It evaluates to exactly the given
real in the final quotient and uses only conditions of a strict prefix. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {D V b : M.Domain} {U : M.Domain → Prop}
local_alias "extM" => extension_l M zf D V D U

/-- Restrict the positive membership table to the earlier forcing.
Soundness comes from atomic truth. Completeness uses one hit per element. -/
theorem trim_name (O : Cond_order_d M D V D) (gen : Generic_d M D V D U)
    {α B R} (link : Row_link_d pairs α B R D V) (base : M.mem b B)
    {W t : M.Domain} {X : (extM).Domain} (val : Qval_d M D V D U t X)
    (hits : ∀ y, y ∈ X → ∃ p s, M.mem p B ∧ U p ∧ Qval_d M D V D U s y ∧
      (∃ i, M.mem i W ∧ Check_d M b i s) ∧ Mem_force_d M D V D p s t) :
    ∃ r, Name_d M B r ∧ Qval_d M D V D U r X := by
  obtain_dep ⟨S, hs, names⟩ := check_image_l zf base W
  let ρ : Env M 3 := ((⟨fun _ => D, fun _ => D⟩ : Env M 1).push V).push t
  let φ : BinarySchema 3 := {
    code := closedₛ mem_force_m (.bound 4) (.bound 3) (.bound 4) .newest (.bound 1) (.bound 2) }
  have read s p : φ.denote ρ s p ↔ Mem_force_d M D V D p s t :=
    readₛ mem_force_sat_l M zf.1 ((ρ.push s).push p)
      (.bound 4) (.bound 3) (.bound 4) .newest (.bound 1) (.bound 2)
  obtain_dep ⟨r, nr, _, graph⟩ := name_comp_l M zf φ ρ B S names
  obtain_dep ⟨Y, vy⟩ := name_value_l (R := V) (z := D) (U := U) (row_name_l link nr)
  have eq : Y = X := by
    apply (extension_ext_l O zf gen).eq_of_same_members
    intro y
    refine (qval_mem_l O zf gen (y := y) vy).trans ?_
    constructor
    · rintro ⟨s, p, edge, hp, vs⟩
      exact (qval_mem_forcing_l O zf gen vs val).mp
        ⟨p, hp, (read s p).mp ((graph s p).mp edge).2.2⟩
    · intro hy
      obtain_dep ⟨p, s, hB, hp, vs, src, force⟩ := hits y hy
      exact ⟨s, p, (graph s p).mpr ⟨(hs s).mpr src, hB, (read s p).mpr force⟩, hp, vs⟩
  exact ⟨r, nr, eq ▸ vy⟩

/-- Properness of the final order and countable domains suffice.
This also applies to finite support systems with a ccc final order. -/
theorem read_with_cover {ω δ F G γ} (hw : M.IsOmega ω) {W}
    (smallW : M.CardinalLessOrEqual pairs W ω)
    (sys : Row_system_d pairs δ F G b) (supp : Row_system_supp_d pairs true ω F)
    (pr : Proper_d pairs ω D V D)
    (lim : BoundedLimit Z ω γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V G) (gen : Generic_d M D V D U) :
    (extM).Models ZFC ∧ ∃ e : M.Domain → (extM).Domain,
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      Function.Injective e ∧ (extM).IsOmega (e ω) ∧
      ∀ X, (extM).MemberSubset X (e W) → ∃ α B R r,
        M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R G ∧
        Generic_d M B R B (fun p => M.mem p B ∧ U p) ∧
        Name_d M B r ∧ Qval_d M D V D U r X := by
  have st := sys.stages γ D V hd hv
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  obtain_dep ⟨κ,hκ⟩ := ZF.exists_hartogsNumber zf pairs ω
  obtain_dep ⟨ez, e, checks, full, inj, omega, _, countOld, cover, _⟩ :=
    proper_extension_l st.order Z gen hw pr gb hκ
  refine ⟨ez, e, checks, full, inj, omega, fun X sub => ?_⟩
  obtain_dep ⟨t, _, val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := U) X
  obtain_dep ⟨Y, inD, small, hits⟩ :=
    subset_witnesses Z st.order gen st.base ez e checks full inj omega ((countOld W).mpr smallW) sub val
  obtain_dep ⟨A, hA, count, hY⟩ := cover D Y inD small
  obtain_dep ⟨α, B, R, ha, hB, hR, cut, link⟩ :=
    common_cut_bounded Z sys supp hw lim hd hv hA count
  have earlier := sys.stages α B R hB hR
  have keep p (hp : e p ∈ Y) : M.mem p B := by
    obtain ⟨q, hq, eq⟩ := (full A _).mp (hY _ hp)
    exact inj eq ▸ cut q hq
  have witnesses : ∀ y, y ∈ X → ∃ p s, M.mem p B ∧ U p ∧ Qval_d M D V D U s y ∧
      (∃ i, M.mem i W ∧ Check_d M b i s) ∧ Mem_force_d M D V D p s t := by
    intro y hy
    obtain_dep ⟨p, s, hp, rest⟩ := hits y hy
    exact ⟨p, s, keep p hp, rest⟩
  obtain_dep ⟨r, nr, vr⟩ := trim_name Z st.order gen link earlier.base val witnesses
  exact ⟨α, B, R, r, ha, hB, hR, prefix_generic Z earlier.order st.order link gen, nr, vr⟩

/-- No new subset of an old countable set first appears at an internal limit of uncountable cofinality.
The index, omega and countability are calculated inside the given models.
The same embedding of the ground works for all reals. -/
theorem read_subsets_bounded {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {ω δ F G γ}
    (hw : M.IsOmega ω) {W} (smallW : M.CardinalLessOrEqual pairs W ω)
    (rule : Row_rule_d pairs true ω φ ρ)
    (proper : Row_pr_rule_d pairs φ ρ) (it : Row_iteration_d pairs true ω b φ ρ δ F G)
    (lim : BoundedLimit Z ω γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V G) (gen : Generic_d M D V D U) :
    (extM).Models ZFC ∧ ∃ e : M.Domain → (extM).Domain,
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      Function.Injective e ∧ (extM).IsOmega (e ω) ∧
      ∀ X, (extM).MemberSubset X (e W) → ∃ α B R r,
        M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R G ∧
        Generic_d M B R B (fun p => M.mem p B ∧ U p) ∧
        Name_d M B r ∧ Qval_d M D V D U r X := by
  exact read_with_cover Z hw smallW it.1 it.2.1
    (row_iteration_proper_l Z hw rule proper it γ D V hd hv) lim hd hv gen

theorem read_subsets {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {ω δ F G γ cf}
    (hw : M.IsOmega ω) {W} (smallW : M.CardinalLessOrEqual pairs W ω)
    (rule : Row_rule_d pairs true ω φ ρ)
    (proper : Row_pr_rule_d pairs φ ρ) (it : Row_iteration_d pairs true ω b φ ρ δ F G)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V G) (gen : Generic_d M D V D U) :
    (extM).Models ZFC ∧ ∃ e : M.Domain → (extM).Domain,
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      Function.Injective e ∧ (extM).IsOmega (e ω) ∧
      ∀ X, (extM).MemberSubset X (e W) → ∃ α B R r,
        M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R G ∧
        Generic_d M B R B (fun p => M.mem p B ∧ U p) ∧
        Name_d M B r ∧ Qval_d M D V D U r X :=
  read_subsets_bounded Z hw smallW rule proper it (bounded_limit_of_large Z hc large) hd hv gen

theorem read_reals {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {ω δ F G γ cf}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ)
    (proper : Row_pr_rule_d pairs φ ρ) (it : Row_iteration_d pairs true ω b φ ρ δ F G)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V G) (gen : Generic_d M D V D U) :
    (extM).Models ZFC ∧ ∃ e : M.Domain → (extM).Domain,
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      Function.Injective e ∧ (extM).IsOmega (e ω) ∧
      ∀ X, (extM).MemberSubset X (e ω) → ∃ α B R r,
        M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R G ∧
        Generic_d M B R B (fun p => M.mem p B ∧ U p) ∧
        Name_d M B r ∧ Qval_d M D V D U r X := by
  obtain_dep ⟨ez, e, checks, _, inj, omega, read⟩ := read_subsets Z hw (W := ω)
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) rule proper it hc large hd hv gen
  exact ⟨ez, e, checks, inj, omega, read⟩

end InfinitaryCombinatorics.CountableSupport

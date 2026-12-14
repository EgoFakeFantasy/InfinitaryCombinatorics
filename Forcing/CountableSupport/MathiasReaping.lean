import Reaping
import LongIterations

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mathias

variable {ω δ F K γ D V b : M.Domain} {U : M.Domain → Prop} {ρ : Env M 0}
local_alias "later" => extension_l M zf D V D U

/-- The reaping number is the cofinality of the length as computed in
the final extension. This statement does not require CH. -/
theorem exact_reaping {cf} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    {ν} (cof : (later).IsCofinality (pairing ez) ν (e γ)) :
    LeastSize (pairing ez) ν (ReapingFamily (later) (e ω)) := by
  obtain_dep ⟨_, seq⟩ := hc.hasCofinalSequence
  have lim := seq.isLimitOrdinal
  obtain_dep ⟨id, bij⟩ := ZF.exists_identityBijection zf pairs ω
  have count : M.CardinalLessOrEqual pairs ω ω := ⟨id, bij.1⟩
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  obtain_dep ⟨_, u, check, full, inj, nat, read⟩ := read_subsets Z hw count rule pr it hc large hd hv gen
  have st := it.1.stages γ D V hd hv
  have eq : u = e := by
    funext a
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf st.base a
    exact qval_unique_l (check a s cs) (chk a s cs)
  subst u
  obtain_dep ⟨_, j, check', _, _, _, both⟩ := bounds Z hw it hc large hd hv gen
  have same : j = e := by
    funext a
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf st.base a
    exact qval_unique_l (check' a s cs) (chk a s cs)
  subst j
  refine ⟨cof.1, ?_, fun μ lt A size => reaping_lower ez nat cof.1.1 (both ν cof).1 lt size⟩
  obtain_dep ⟨C, G, table⟩ := stage_formula Z it.1 lim.1 hd hv gen e chk full inj ω
  apply reaping_upper ez (F := e F) (C := C) (G := G) cof
  · intro a ha
    obtain ⟨α, hα, rfl⟩ := (full γ a).mp ha
    obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z it.1 hd hα
    have link := it.1.links α γ B R D V hb hr hd hv (lim.1.transitive.memberSubset hα)
    obtain_dep ⟨j, h⟩ := prefix_model Z (it.1.stages α B R hb hr).order st.order link gen
    obtain_dep ⟨w, wn⟩ := ZF.exists_omega (ZFC.models_zf_l h.zfc)
    obtain_dep ⟨P, power⟩ := ZF.exists_powerSet (ZFC.models_zf_l h.zfc) w
    obtain_dep ⟨Y, sub, big, choose⟩ := unsplit Z hw it lim hα hb hr hd hv gen h nat
      (X := j P) (fun x hx => by
        obtain ⟨y, _, eq⟩ := (h.full P x).mp hx
        exact ⟨y, eq⟩)
    refine ⟨Y, ⟨sub, big⟩, ?_⟩
    intro X xw stage split
    obtain_dep ⟨r, nr, val⟩ := (table α B R hα hb hr X xw).mp stage
    obtain_dep ⟨x, vx⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ U p) nr
    have eq := qval_unique_l (h.names x r vx) val
    subst X
    have xp := (power x).mpr ((PrefixMap.real_iff Z h st.order gen wn nat x).mp xw)
    obtain_dep ⟨n, hn, side⟩ := choose _ ((h.full P _).mpr ⟨x, xp, rfl⟩)
    obtain_dep ⟨⟨a, ha, na, ax⟩, b, hb, nb, bx⟩ := split n hn
    exact side.elim (fun yes => bx (yes b hb nb)) (fun no => no a ha na ax)
  intro X sub
  obtain_dep ⟨α, B, R, r, ha, hb, hr, _, nr, val⟩ := read X sub
  refine ⟨e α, (full γ _).mpr ⟨α, ha, rfl⟩, ?_⟩
  intro a h ia
  obtain ⟨β, hβ, rfl⟩ := (full γ a).mp h
  obtain_dep ⟨P, L, hp, hl⟩ := prefix_rows Z it.1 hd hβ
  have le := (lim.1.mem hβ).transitive.memberSubset ((image_member_l e inj full).mp ia)
  exact (table β P L hβ hp hl X sub).mpr
    ⟨r, row_name_l (it.1.links α β B R P L hb hr hp hl le) nr, val⟩

/-- All four invariants and the continuum in the same extension. -/
theorem omega_two_reaping {κ P} (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := pairing ez
      (later).IsHartogsNumber I (e κ) (e ω) ∧ (later).IsHartogsNumber I (e γ) (e κ) ∧
      (later).IsRegularCardinal I (e γ) ∧
      LeastSize I (e γ) (UnboundedFamily I (e ω)) ∧
      LeastSize I (e γ) (SplittingFamily (later) (e ω)) ∧
      LeastSize I (e γ) (DominatingFamily I (e ω)) ∧
      LeastSize I (e γ) (ReapingFamily (later) (e ω)) ∧
      ∃ Q, (later).IsPowerSetOf Q (e ω) ∧ (later).IsCardinalOf I (e γ) Q := by
  obtain_dep ⟨ez, e, chk, full, inj, nat, first, second, reg, ub, split, dom, cont⟩ :=
    omega_two Z hw one two power ch it hd hv gen
  obtain ⟨wk, kg, _, _, gr⟩ := successor_facts Z hw one two
  exact ⟨ez, e, chk, full, inj, nat, first, second, reg, ub, split, dom,
    exact_reaping Z hw it gr (two.1.transitive κ kg ω wk) hd hv gen ez e chk reg, cont⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport

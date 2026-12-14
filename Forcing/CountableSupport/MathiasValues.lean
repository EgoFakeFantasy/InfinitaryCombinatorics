import CofinalBounds
import MathiasSplitting

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mathias

variable {ω δ F K γ D V b α B R : M.Domain} {U : M.Domain → Prop} {ρ : Env M 0}
local_alias "later" => extension_l M zf D V D U

theorem dominate_prefix (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (lim : M.IsLimitOrdinal γ) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {j} (h : PrefixMap Z B R D V U j)
    {v : (later).Domain} (nat : (later).IsOmega v) :
    let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    ∃ g, (later).IsSetFunctionFromTo I g v v ∧ ∀ y,
      (later).IsSetFunctionFromTo I (j y) v v → Strict_d (later) v (j y) g := by
  intro I
  obtain_dep ⟨η, sat, H, sub, g⟩ := factor_after Z hw presentation.projections.toOrdered
    it lim ha hb hr hd hv gen h
  obtain_dep ⟨w, wn, pos⟩ := (formula_iff h.zfc η).mp sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  subst v
  obtain_dep ⟨d, fn, bound⟩ := dominates h.zfc ez wn pos j h.injective h.full nat sub g
  exact ⟨d, fn, fun y hy => bound y (reflect_graph h.zfc ez j h.injective h.full hy)⟩

/-- Every smaller family has a strict eventual upper bound. A family of
size at most the final cofinality strictly dominates every function. -/
theorem bounds {cf} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
      ∀ ν, (later).IsCofinality I ν (e γ) →
        SmallBounded (M := later) I (e ω) ν ∧ CofinalBounds (M := later) I (e ω) ν := by
  obtain_dep ⟨_, seq⟩ := hc.hasCofinalSequence
  have lim := seq.isLimitOrdinal
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs ω ω
  obtain_dep ⟨id, bij⟩ := ZF.exists_identityBijection zf pairs ω
  have small : M.CardinalLessOrEqual pairs ω ω := ⟨id, bij.1⟩
  have count := ZF.countable_product_l pairs zf hw small small prod
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  obtain_dep ⟨ez, e, chk, full, inj, nat, read⟩ :=
    read_subsets Z hw count rule pr it hc large hd hv gen
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    e inj full prod
  refine ⟨ez, e, chk, full, inj, nat, ?_⟩
  intro I ν cof
  constructor
  · intro μ X lt size family
    obtain_dep ⟨α, B, R, ha, hb, hr, j, h, old⟩ :=
      common_prefix Z it.1 lim.1 hd hv gen ez e chk full inj (W := W) (by
        intro x hx
        obtain_dep ⟨a, P, L, r, aγ, ap, al, _, nr, val⟩ := read x hx
        exact ⟨a, P, L, r, aγ, ap, al, nr, val⟩) cof lt size
        (fun x hx => graph_sub ez square (family x hx))
    obtain_dep ⟨g, fn, all⟩ := dominate_prefix Z hw it lim ha hb hr hd hv gen ez h nat
    refine ⟨g, fn, ?_⟩
    intro x hx
    obtain ⟨y, rfl⟩ := old x hx
    exact all y (family _ hx)
  obtain_dep ⟨C, G, table⟩ := stage_formula Z it.1 lim.1 hd hv gen e chk full inj W
  apply cofinal_bounds ez (F := e F) (C := C) (G := G) square cof
  · intro a ha
    obtain ⟨α, hα, rfl⟩ := (full γ a).mp ha
    obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z it.1 hd hα
    have link := it.1.links α γ B R D V hb hr hd hv (lim.1.transitive.memberSubset hα)
    obtain_dep ⟨j, h⟩ := prefix_model Z (it.1.stages α B R hb hr).order
      (it.1.stages γ D V hd hv).order link gen
    obtain_dep ⟨g, fn, all⟩ := dominate_prefix Z hw it lim hα hb hr hd hv gen ez h nat
    refine ⟨g, fn, ?_⟩
    intro f hf stage
    obtain_dep ⟨r, nr, val⟩ := (table α B R hα hb hr f (graph_sub ez square hf)).mp stage
    obtain_dep ⟨y, vy⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ U p) nr
    have eq := qval_unique_l (h.names y r vy) val
    subst f
    exact all y hf
  intro f hf
  have sub := graph_sub ez square hf
  obtain_dep ⟨α, B, R, r, ha, hb, hr, _, nr, val⟩ := read f sub
  refine ⟨e α, (full γ _).mpr ⟨α, ha, rfl⟩, ?_⟩
  intro a h ia
  obtain ⟨β, hβ, rfl⟩ := (full γ a).mp h
  obtain_dep ⟨P, L, hp, hl⟩ := prefix_rows Z it.1 hd hβ
  have le := (lim.1.mem hβ).transitive.memberSubset ((image_member_l e inj full).mp ia)
  exact (table β P L hβ hp hl f sub).mpr
    ⟨r, row_name_l (it.1.links α β B R P L hb hr hp hl le) nr, val⟩

/-- In the internal extension, 𝔟 = 𝔡 = cf(γ). The cofinality is
computed in that extension and need not be assumed preserved. -/
theorem exact_values {cf} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
      ∀ ν, (later).IsCofinality I ν (e γ) →
        LeastSize I ν (UnboundedFamily I (e ω)) ∧ LeastSize I ν (DominatingFamily I (e ω)) := by
  obtain_dep ⟨ez, e, chk, full, inj, nat, both⟩ := bounds Z hw it hc large hd hv gen
  exact ⟨ez, e, chk, full, inj, nat, fun ν cof =>
    exact_bd ez nat cof.1 (both ν cof).1 (both ν cof).2⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport

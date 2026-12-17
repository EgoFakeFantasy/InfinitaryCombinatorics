import CofinalBounds
import FamilyReading
import FiniteChain

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ F K γ D V b α B R : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Every smaller family has a strict eventual upper bound. A family of
size at most the final cofinality strictly dominates every function. -/
theorem bounds_of_dominating {cf} (hw : M.IsOmega ω)
    (sys : Row_system_d pairs δ F K b) (supp : Row_system_supp_d pairs true ω F)
    (pr : Proper_d pairs ω D V D)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (dom : ∀ {α B R}, M.mem α γ → Entry_d M α B F → Entry_d M α R K →
      ∀ (ez : (later).Models ZFC) {j}, PrefixMap Z B R D V U j →
      ∀ {v : (later).Domain}, (later).IsOmega v →
        let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
        ∃ g, (later).IsSetFunctionFromTo I g v v ∧ ∀ y,
          (later).IsSetFunctionFromTo I (j y) v v → Strict_d (later) v (j y) g) :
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
  obtain_dep ⟨ez, e, chk, full, inj, nat, read⟩ :=
    read_with_cover Z hw count sys supp pr (bounded_limit_of_large Z hc large) hd hv gen
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    e inj full prod
  refine ⟨ez, e, chk, full, inj, nat, ?_⟩
  intro I ν cof
  constructor
  · intro μ X lt size family
    obtain_dep ⟨α, B, R, ha, hb, hr, j, h, old⟩ :=
      common_prefix Z sys lim.1 hd hv gen ez e chk full inj (W := W) (by
        intro x hx
        obtain_dep ⟨a, P, L, r, aγ, ap, al, _, nr, val⟩ := read x hx
        exact ⟨a, P, L, r, aγ, ap, al, nr, val⟩) cof lt size
        (fun x hx => graph_sub ez square (family x hx))
    obtain_dep ⟨g, fn, all⟩ := dom ha hb hr ez h nat
    refine ⟨g, fn, ?_⟩
    intro x hx
    obtain ⟨y, rfl⟩ := old x hx
    exact all y (family _ hx)
  obtain_dep ⟨C, G, table⟩ := stage_formula Z sys lim.1 hd hv gen e chk full inj W
  apply cofinal_bounds ez (F := e F) (C := C) (G := G) square cof
  · intro a ha
    obtain ⟨α, hα, rfl⟩ := (full γ a).mp ha
    obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd hα
    have link := sys.links α γ B R D V hb hr hd hv (lim.1.transitive.memberSubset hα)
    obtain_dep ⟨j, h⟩ := prefix_model Z (sys.stages α B R hb hr).order
      (sys.stages γ D V hd hv).order link gen
    obtain_dep ⟨g, fn, all⟩ := dom hα hb hr ez h nat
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
  obtain_dep ⟨P, L, hp, hl⟩ := prefix_rows Z sys hd hβ
  have le := (lim.1.mem hβ).transitive.memberSubset ((image_member_l e inj full).mp ia)
  exact (table β P L hβ hp hl f sub).mpr
    ⟨r, row_name_l (sys.links α β B R P L hb hr hp hl le) nr, val⟩

theoremₛ finite_domains (hw : M.IsOmega ω) (h : Row_system_supp_d pairs false ω F) :
    Row_system_supp_d pairs true ω F := by
  intro α B hb p hp
  obtain_dep ⟨d,coord,fin⟩ := h α B hb p hp
  exact ⟨d,coord,ZF.finite_countable_l pairs zf hw fin⟩

theoremₛ exact_finite {φ : UnarySchema 2} (spec : Definable.IsCCC.{u} φ) {cf}
    (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema φ))
      (Definable.nilEnv ω) δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (dom : ∀ {α B R}, M.mem α γ → Entry_d M α B F → Entry_d M α R K →
      ∀ (ez : (later).Models ZFC) {j}, PrefixMap Z B R D V U j →
      ∀ {v : (later).Domain}, (later).IsOmega v →
        let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
        ∃ g, (later).IsSetFunctionFromTo I g v v ∧ ∀ y,
          (later).IsSetFunctionFromTo I (j y) v v → Strict_d (later) v (j y) g) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
      ∀ ν, (later).IsCofinality I ν (e γ) →
        LeastSize I ν (UnboundedFamily I (e ω)) ∧ LeastSize I ν (DominatingFamily I (e ω)) := by
  have cc := Definable.chain Z φ spec hw it γ D V hd hv
  have pr := ccc_proper_l (it.1.stages γ D V hd hv).order Z hw cc
  obtain_dep ⟨ez,e,chk,full,inj,nat,both⟩ :=
    bounds_of_dominating Z hw it.1 (finite_domains Z hw it.2.1) pr hc large hd hv gen dom
  exact ⟨ez,e,chk,full,inj,nat,fun ν cof =>
    exact_bd ez nat cof.1 (both ν cof).1 (both ν cof).2⟩

end InfinitaryCombinatorics.CountableSupport

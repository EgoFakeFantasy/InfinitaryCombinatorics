import MillerBranch
import MathiasSplitting
import CofinalBounds

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller

variable {ω δ F K γ D V b α B R : M.Domain} {U : M.Domain → Prop} {ρ : Env M 0}
local_alias "later" => extension_l M zf D V D U


/-- No function of the earlier model dominates the generic branch. -/
theorem unbounded {N : Structure.{u}} (Z' : N.Models ZFC) {A T S} (hw : M.IsOmega ω)
    (pos : Poset_d pairs ω A T S) (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun q => N.mem (j q) H)) :
    let I := kpair_interpretation_l N Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
    ∃ g, N.IsSetFunctionFromTo I g (j ω) (j ω) ∧
      ∀ f, M.IsSetFunctionFromTo pairs f ω ω → ¬ LeStar N (j ω) g (j f) := by
  intro I
  obtain_dep ⟨g, fn, law⟩ := branch Z Z' hw pos j inj full sub gen
  refine ⟨g, fn, ?_⟩
  rintro f hf ⟨a, ha, le⟩
  obtain ⟨n, hn, rfl⟩ := (full ω a).mp ha
  obtain_dep ⟨p, hp, i, hi, ni, x, y, ix, xy, fix⟩ := beat_dense Z hw pos gen hf hn
  have edge := image_entry_iff_l j inj full (KP.exists_pair kp) Z'.1
  have mem {x y} : N.mem (j x) (j y) ↔ M.mem x y := image_member_l j inj full
  rcases le _ (mem.mpr hi) (mem.mpr ni) _ _ (law p i y hp hi fix) ((edge _ _ _).mp ix) with eq | lt
  · exact KP.mem_irrefl_d kp x ((inj eq) ▸ xy)
  · have hx := hf.output_mem_of_pairMember ix
    exact KP.mem_irrefl_d kp x (((hw.isOrdinal kp).mem hx).transitive y (mem.mp lt) x xy)

theorem escape_prefix (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (lim : M.IsLimitOrdinal γ) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {j} (h : PrefixMap Z B R D V U j)
    {v : (later).Domain} (nat : (later).IsOmega v) :
    let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    ∃ g, (later).IsSetFunctionFromTo I g v v ∧ ∀ y,
      (later).IsSetFunctionFromTo I (j y) v v → ¬ LeStar (later) v g (j y) := by
  intro I
  obtain_dep ⟨η, sat, H, sub, g⟩ := factor_after Z hw presentation.projections.toOrdered
    it lim ha hb hr hd hv gen h
  obtain_dep ⟨w, wn, pos⟩ := (formula_iff h.zfc η).mp sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  subst v
  obtain_dep ⟨d, fn, bound⟩ := unbounded h.zfc ez wn pos j h.injective h.full sub g
  exact ⟨d, fn, fun y hy => bound y (reflect_graph h.zfc ez j h.injective h.full hy)⟩

/-- In every internal Miller iteration of uncountable ground cofinality,
𝔡 is at least the final cofinality of the length. -/
theorem dominating_lower {cf} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
      ∀ ν, (later).IsCofinality I ν (e γ) →
        ∀ μ X, μ ∈ ν → (later).CardinalLessOrEqual I X μ → ¬ DominatingFamily I (e ω) X := by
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
  intro μ X lt size family
  obtain_dep ⟨α, B, R, ha, hb, hr, j, h, old⟩ :=
    common_prefix Z it.1 lim.1 hd hv gen ez e chk full inj (W := W) (by
      intro x hx
      obtain_dep ⟨a, P, L, r, aγ, ap, al, _, nr, val⟩ := read x hx
      exact ⟨a, P, L, r, aγ, ap, al, nr, val⟩) cof lt size
      (fun x hx => graph_sub ez square (family.1 x hx))
  obtain_dep ⟨g, fn, all⟩ := escape_prefix Z hw it lim ha hb hr hd hv gen ez h nat
  obtain_dep ⟨x, hx, le⟩ := family.2 g fn
  obtain ⟨y, rfl⟩ := old x hx
  exact all y (family.1 _ hx) le

end Miller

end InfinitaryCombinatorics.CountableSupport

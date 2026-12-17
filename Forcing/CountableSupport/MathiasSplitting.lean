import MathiasReal
import FamilyReading

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ F K γ D V b α B R : M.Domain} {U : M.Domain → Prop}
local_alias "earlier" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U

/-- A coordinate above any strict prefix at a limit. -/
theorem factor_after_for {countable : Bool} {φ : UnarySchema 2} {ρ : Env M 0}
    (hw : M.IsOmega ω) (spec : Definable.Ordered.{u} φ)
    (it : Row_iteration_d pairs countable ω b (successor (Definable.nameSchema φ)) ρ δ F K)
    (lim : M.IsLimitOrdinal γ) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    {j} (h : PrefixMap Z B R D V U j) :
    ∃ η : Env (earlier) 3, Formula.satisfies η φ.code.erase ∧
      ∃ H, (later).MemberSubset H (j (η.bound 1)) ∧
        Generic_d (earlier) (η.bound 1) (η.bound 2) (η.bound 1) (fun q => j q ∈ H) := by
  obtain_dep ⟨β, succ⟩ := KP.exists_successor kp α
  obtain_dep ⟨ξ, hξ, aξ⟩ := lim.2.2 α ha
  have hβ : M.mem β γ := by
    rcases Structure.IsOrdinal.trichotomy Z.1 (KP.successor_isOrdinal kp (lim.1.mem ha) succ)
      (lim.1.mem hξ) (KP.difference_exists_d kp) (KP.intersection_exists_d kp β ξ) with eq | lt | gt
    · exact (Z.1.eq_of_same_members β ξ eq).symm ▸ hξ
    · exact lim.1.transitive ξ hξ β lt
    · rcases (succ ξ).mp gt with lt | eq
      · exact (KP.mem_irrefl_d kp ξ ((lim.1.mem hξ).transitive α aξ ξ lt)).elim
      · exact (KP.mem_irrefl_d kp ξ ((Z.1.eq_of_same_members ξ α eq).symm ▸ aξ)).elim
  obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z it.1 hd hβ
  exact factor_at_for Z hw spec it succ (lim.1.transitive.memberSubset hβ) hb hr hc hs hd hv gen h

theorem factor_after {φ : UnarySchema 2} {ρ : Env M 0}
    (hw : M.IsOmega ω) (spec : Definable.Ordered.{u} φ)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema φ)) ρ δ F K)
    (lim : M.IsLimitOrdinal γ) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    {j} (h : PrefixMap Z B R D V U j) :
    ∃ η : Env (earlier) 3, Formula.satisfies η φ.code.erase ∧
      ∃ H, (later).MemberSubset H (j (η.bound 1)) ∧
        Generic_d (earlier) (η.bound 1) (η.bound 2) (η.bound 1) (fun q => j q ∈ H) :=
  factor_after_for Z hw spec it lim ha hb hr hd hv gen h

theorem PrefixMap.same_omega {j} (h : PrefixMap Z B R D V U j)
    (L : Cond_order_d M D V D) (gen : Generic_d M D V D U)
    {w : (earlier).Domain} {v : (later).Domain} (hw : (earlier).IsOmega w)
    (hv : (later).IsOmega v) : j w = v := by
  have ez := preserves_zf_l L zf gen
  have hj := image_omega_l (hEN := ez.1) j h.injective h.full (ZFC.models_zf_l h.zfc)
    (internal_foundation_l L zf gen) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP ez) T (j w))
  exact ez.1.eq_of_same_members _ _ (fun i => ⟨hj.2 _ hv.1 i, hv.2 _ hj.1 i⟩)

/-- One unbounded subset of internal ω, almost contained in or almost
disjoint from each family member. The threshold may depend on the member. -/
def Unsplit (N : Structure.{u}) (w X : N.Domain) : Prop :=
  ∃ Y, N.MemberSubset Y w ∧ (∀ n, N.mem n w → ∃ m, N.mem m Y ∧ N.mem n m) ∧
    ∀ x, N.mem x X → ∃ n, N.mem n w ∧
      ((∀ m, N.mem m Y → N.mem n m → N.mem m x) ∨
       (∀ m, N.mem m Y → N.mem n m → ¬ N.mem m x))

namespace Mathias

theorem unsplit {ρ : Env M 0} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (lim : M.IsLimitOrdinal γ) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    {j} (h : PrefixMap Z B R D V U j) {v X : (later).Domain} (nat : (later).IsOmega v)
    (old : ∀ x, x ∈ X → ∃ y, j y = x) : Unsplit (later) v X := by
  obtain_dep ⟨η, sat, H, sub, g⟩ := factor_after Z hw presentation.projections.toOrdered
    it lim ha hb hr hd hv gen h
  obtain_dep ⟨w, wn, pos⟩ := (formula_iff h.zfc η).mp sat
  have L := (it.1.stages γ D V hd hv).order
  obtain_dep ⟨Y, yw, big, tail⟩ := real h.zfc (preserves_zfc_l L Z gen) wn pos j
    h.injective h.full sub g
  rw [← PrefixMap.same_omega Z h L gen wn nat]
  refine ⟨Y, yw, big, ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := old x hx
  obtain_dep ⟨q, hq, s, a, qs, side⟩ := pure h.zfc wn pos g y
  obtain_dep ⟨n, hn, bound⟩ := tail q s a hq qs
  refine ⟨n, hn, ?_⟩
  rcases side with yes | no
  · left
    intro m hm nm
    obtain ⟨i, hi, rfl⟩ := (h.full a m).mp (bound m hm nm)
    exact (image_member_l j h.injective h.full).mpr (yes i hi)
  · right
    intro m hm nm
    obtain ⟨i, hi, rfl⟩ := (h.full a m).mp (bound m hm nm)
    exact fun bad => no i hi ((image_member_l j h.injective h.full).mp bad)

/-- In a Mathias iteration of uncountable ground cofinality, no family
smaller than the final cofinality of the length is splitting. -/
theorem splitting_lower {ρ : Env M 0} {cf} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
      ∀ ν μ X, (later).IsCofinality I ν (e γ) → μ ∈ ν →
        (later).CardinalLessOrEqual I X μ → (∀ x, x ∈ X → (later).MemberSubset x (e ω)) →
        Unsplit (later) (e ω) X := by
  obtain_dep ⟨_, seq⟩ := hc.hasCofinalSequence
  obtain_dep ⟨f, id⟩ := ZF.exists_identityBijection zf pairs ω
  have small : M.CardinalLessOrEqual pairs ω ω := ⟨f, id.1⟩
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  obtain_dep ⟨ez, e, chk, full, inj, nat, read⟩ :=
    read_families Z hw small rule pr it hc large hd hv gen
  refine ⟨ez, e, chk, full, inj, nat, ?_⟩
  intro I ν μ X cof lt size sub
  obtain_dep ⟨α, B, R, ha, hb, hr, j, h, old⟩ := read ν μ X cof lt size sub
  exact unsplit Z hw it seq.isLimitOrdinal ha hb hr hd hv gen h nat old

end Mathias

end InfinitaryCombinatorics.CountableSupport

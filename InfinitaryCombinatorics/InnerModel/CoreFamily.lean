import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoveringTheorem

/-! # Counting the core power set in the ambient model

The ordinal which indexes the power set in K need only be bounded by
the ambient Hartogs number. All size tests on the resulting cover use
ambient injections, including the test used to thin the family.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

/-- A single member suffices for each request of size at most μ. -/
set_predicate CofinalBlocks / cofinalBlocks_m (κ μ P) in M using I :=
  ⟪(∀ Y ∈ P, Y ⊆ κ ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,μ)) ∧
    ∀ X, X ⊆ κ → Formula.satisfies_cardinalLessOrEqual_iff(X,μ) → ∃ Y ∈ P, X ⊆ Y⟫

set_predicate BlockFamily / blockFamily_m (κ μ θ P) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(P,θ) ∧ CofinalBlocks(κ,μ,P)⟫

set_predicate Blocks / blocks_m (κ μ θ) in M using I :=
  ⟪∃ P, BlockFamily(κ,μ,θ,P)⟫

end

variable {ω κ μ θ : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (no : ¬ Im_measurable_d Z)
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω, dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw no

/-- One family of size at most κ⁺, containing precisely the subsets of
κ belonging to K. The comparison of Hartogs numbers is one-sided. -/
theoremₛ corePower (card : M.IsUncountableCardinal I ω κ)
    (next : M.IsHartogsNumber I θ κ) :
    ∃ P, M.CardinalLessOrEqual I P θ ∧
      ∀ x, M.mem x P ↔ M.MemberSubset x κ ∧ Dj_core_d k ω x := by
  let a : D.Domain := ⟨κ, dj_core_ordinal_l Z _ card.1.1⟩
  have im := dj_core_inner_l Z ω
  have ca := KP.kp_cardinal_reflect_l l k e im.inj im.full (a := a) card.1
  have wk : D.mem o a := show M.mem ω κ from card.2
  have inf : D.IsInfiniteCardinal J o a :=
    ⟨ca, ZF.exists_inclusionInjection W J (ca.1.transitive o wk)⟩
  obtainₛ Q, power := ⟪𝒫(a)⟫ via W
  obtain_dep ⟨b, nb⟩ := ZF.exists_hartogsNumber W J a
  obtain_dep ⟨_, bij⟩ := dj_core_gch_l C hw no o a Q b (dj_core_omega_l Z hw) inf power nb
  have bound : M.MemberSubset b.val θ := by
    intro x xb
    obtain_dep ⟨y, yb, rfl⟩ := (im.full b x).mp xb
    have oy := nb.1.mem yb
    obtain_dep ⟨_, f⟩ := (nb.2 y oy).mp yb
    exact (next.2 _ ((KP.kp_ord_image_l l k e im.inj im.full).mp oy)).mpr
      ⟨_, KP.kp_injection_image_l l k e im.inj im.full f⟩
  obtainₛ _, inc := ⟪b.val ↪ θ⟫ using I via bound
  refine ⟨Q.val, ZF.exists_compositionInjection Z I
    (KP.kp_injection_image_l l k e im.inj im.full bij.1) inc, ?_⟩
  intro x
  constructor
  · intro xq
    let y : D.Domain := ⟨x, Q.property.transitive_l Z xq⟩
    exact ⟨KP.kp_sub_image_l (M := D) (N := M) e im.full ((power y).mp xq), y.property⟩
  · rintro ⟨sub, core⟩
    let y : D.Domain := ⟨x, core⟩
    exact (power y).mpr (fun z h => sub z.val h)

/-- Thin a counted core power set by the ambient size bound. -/
theoremₛ blocksOfCore (ord : M.IsOrdinal κ)
    (size : M.IsUncountableCardinal I ω μ)
    (count : ∃ P, M.CardinalLessOrEqual I P θ ∧
      ∀ x, M.mem x P ↔ M.MemberSubset x κ ∧ Dj_core_d k ω x) :
    Blocks I κ μ θ := by
  obtain_dep ⟨P, ⟨_, inj⟩, power⟩ := count
  obtainₛ R, cut := ⟪Y ∈ P | Formula.satisfies_cardinalLessOrEqual_iff(Y,μ)⟫ via Z using I
  have sub : M.MemberSubset R P := fun y h => ((cut y).mp h).1
  obtainₛ _, inc := ⟪R ↪ P⟫ using I via sub
  refine ⟨R, ZF.exists_compositionInjection Z I inc inj, ?_, ?_⟩
  · intro y yr
    obtain ⟨yp, small⟩ := (cut y).mp yr
    exact ⟨((power y).mp yp).1, small⟩
  · intro x xk small
    have cover := dj_cover_l C hw no size ord xk small
    obtain_dep ⟨y, core, xy, yk, sy⟩ :=
      cover.shrink_l Z hw (dj_core_ordinal_l Z _ ord) xk
    exact ⟨y, (cut y).mpr ⟨(power y).mpr ⟨yk, core⟩, sy⟩, xy⟩

/-- A uniform upper bound for all uncountable block sizes below κ.
No regularity and no strong-limit hypothesis on κ or μ. -/
theoremₛ coreBlocks (card : M.IsUncountableCardinal I ω κ)
    (size : M.IsUncountableCardinal I ω μ) (next : M.IsHartogsNumber I θ κ) :
    Blocks I κ μ θ :=
  blocksOfCore C hw no card.1.1 size (corePower C hw no card next)

/-- Below κ we need only κ many blocks. Inside K, put the ordinal
and ω under one infinite cardinal below κ. Its Hartogs number in K
is at most κ, and every subset of the ordinal in K is hereditarily
small for that Hartogs number. -/
theoremₛ boundedCore {α : M.Domain} (card : M.IsUncountableCardinal I ω κ)
    (ak : M.mem α κ) (size : M.IsUncountableCardinal I ω μ) :
    Blocks I α μ κ := by
  have ord := card.1.1.mem ak
  apply blocksOfCore C hw no ord size
  let a : D.Domain := ⟨α, dj_core_ordinal_l Z _ ord⟩
  let c : D.Domain := ⟨κ, dj_core_ordinal_l Z _ card.1.1⟩
  have im := dj_core_inner_l Z ω
  have cc := KP.kp_cardinal_reflect_l l k e im.inj im.full (a := c) card.1
  have ac : D.mem a c := ak
  have wc : D.mem o c := card.2
  obtain_dep ⟨r, rc, inf, ar, _⟩ := ZF.common_cardinal_l J W cc.1 wc ac ac
  obtain_dep ⟨t, next⟩ := ZF.exists_hartogsNumber W J r
  have sub : D.MemberSubset t c := by
    rcases KP.ordinal_trichotomy_l l next.1 cc.1 with eq | tc | ct
    · exact eq ▸ fun _ h => h
    · exact cc.1.transitive t tc
    exact (ZF.cardinal_not_le_member_l J W cc rc ((next.2 c cc.1).mp ct)).elim
  have wo := dj_core_omega_l Z hw
  have lim := (ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo inf next).isLimitOrdinal
  have rt := (next.2 r inf.1.1).mpr
    (ZF.exists_inclusionInjection W J (source := r) (fun _ h => h))
  obtainₛ Q, pow := ⟪𝒫(a)⟫ via W
  obtain_dep ⟨_, inj⟩ := dj_core_count_l C hw no (P := Q) wo inf next (fun x m =>
    ZF.hmem_of_subset_l J W lim (cc.1.mem ac).transitive ((pow x).mp m) rt ar)
  obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection W J sub
  obtain_dep ⟨_, into⟩ := ZF.exists_compositionInjection W J inj inc
  refine ⟨Q.val, ⟨_, KP.kp_injection_image_l l k e im.inj im.full into⟩, ?_⟩
  intro x
  constructor
  · intro xq
    let y : D.Domain := ⟨x, Q.property.transitive_l Z xq⟩
    exact ⟨KP.kp_sub_image_l (M := D) (N := M) e im.full ((pow y).mp xq), y.property⟩
  · rintro ⟨sx, core⟩
    exact (pow ⟨x, core⟩).mpr (fun z h => sx z.val h)

end InfinitaryCombinatorics.DoddJensen

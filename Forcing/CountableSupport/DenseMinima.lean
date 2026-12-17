import SplittingNumbers

/-! The pseudointersection and distributivity numbers. The upper
bound for 𝔥 uses an empty intersection. Its lower bound works
below every infinite condition, as required for non-density. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics
open YesMetaZFC.SetTheory.Combinatorics
variable {w X Y P N F p h s k b d α γ : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

/-- The intersection may be nonempty. It must fail to be dense
below some infinite set in the almost-inclusion ordering. -/
set_predicate Miss_d / miss_m (w G) in M using I :=
  ⟪(∀ D ∈ G, sp_dense_sat_l(w,D)) ∧ ∃ B, sp_inf_sat_l(w,B) ∧
    ¬ ∃ X, sp_inf_sat_l(w,X) ∧ fe_subset_sat_l(w,X,B) ∧ ∀ D ∈ G, X ∈ D⟫

set_predicate PAt_d / pAt_m (w p) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(p) ∧
    (∃ S, Formula.satisfies_cardinalLessOrEqual_iff(S,p) ∧ sp_p_witness_sat_l(w,S)) ∧
    ∀ μ ∈ p, ∀ S, Formula.satisfies_cardinalLessOrEqual_iff(S,μ) → ¬ sp_p_witness_sat_l(w,S)⟫

set_predicate HAt_d / hAt_m (w h) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(h) ∧
    (∃ G, Formula.satisfies_cardinalLessOrEqual_iff(G,h) ∧ miss_sat_l(w,G)) ∧
    ∀ μ ∈ h, ∀ G, Formula.satisfies_cardinalLessOrEqual_iff(G,μ) → ¬ miss_sat_l(w,G)⟫
end

theoremₛ missed (hw : M.IsOmega w) {G} (no : Sp_h_witness_d pairs w G) :
    Miss_d pairs w G := by
  have big : Sp_inf_d pairs w w :=
    ⟨fun _ h => h,fun ⟨n,hn,size⟩ => ZF.omega_not_le_finite_l pairs zf hw n hn size⟩
  refine ⟨no.1,w,big,?_⟩
  rintro ⟨X,big,_,all⟩
  exact no.2 ⟨X,big,all⟩

/-- Failure of density yields a strong finite intersection family
with no infinite pseudointersection at any infinite cardinal bound. -/
theoremₛ centered_of_miss (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w α)
    {G} (cap : M.CardinalLessOrEqual pairs G α) (bad : Miss_d pairs w G) :
    ∃ S, M.CardinalLessOrEqual pairs S α ∧ Sp_p_witness_d pairs w S := by
  obtain_dep ⟨dense,B,big,no⟩ := bad
  apply Classical.byContradiction
  intro never
  exact no (sp_dense_meet_on_l pairs Z hw inf cap big dense fun S size sets center =>
    Classical.byContradiction fun none => never ⟨S,size,sets,center,none⟩)

theoremₛ small_families (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (count : M.CardinalLessOrEqual pairs F w) :
    ¬ Sp_p_witness_d pairs w F ∧ ¬ Miss_d pairs w F := by
  have ok S (size : M.CardinalLessOrEqual pairs S w) : ¬ Sp_p_witness_d pairs w S := by
    rintro ⟨sets,center,no⟩
    exact no (sp_countable_centered_pseudo_l pairs zf hw power sets center size)
  refine ⟨ok F count,fun bad => ?_⟩
  obtain_dep ⟨S,size,fail⟩ := centered_of_miss Z hw
    ⟨ZF.omega_cardinal_l pairs zf hw,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩ count bad
  exact ok S size fail

theoremₛ first_successor (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w) :
    M.IsCardinalSuccessor pairs k w := by
  have wc := ZF.omega_cardinal_l pairs zf hw
  refine ⟨one.isCardinal zf pairs,(one.2 w wc.1).mpr
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)),fun a card wa => ?_⟩
  rcases KP.ordinal_trichotomy_l kp one.1 card.1 with eq | ka | ak
  · exact .inl eq
  · exact .inr ka
  rcases card.eq_or_mem_of_cardinalLessOrEqual zf pairs wc ((one.2 a card.1).mp ak) with eq | aw
  · exact (KP.mem_irrefl_d kp w (eq ▸ wa)).elim
  exact (KP.mem_irrefl_d kp w (wc.1.transitive a aw w wa)).elim

/-- Use the upstream witnesses of exact size ω₁, with a separate
lower bound for the stronger non-density formulation of 𝔥. -/
theoremₛ ph_of_cf_s (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (one : M.IsHartogsNumber pairs k w) (split : Values.SplitLeast_d pairs w s)
    (cof : M.IsCofinality pairs k s) : PAt_d pairs w k ∧ HAt_d pairs w k := by
  obtain ⟨card,sp⟩ := (split_number Z hw power s).mp split
  obtain_dep ⟨⟨S,ss,ps⟩,⟨G,gs,miss⟩,low⟩ := sp_p_h_omega1_l pairs Z hw power
    (first_successor Z hw one) card sp cof
  obtain_dep ⟨i,hi⟩ := ss.2.symm zf pairs
  obtain_dep ⟨j,hj⟩ := gs.2.symm zf pairs
  refine ⟨⟨ss.1,⟨S,⟨i,hi.1⟩,ps⟩,fun a lt X size => (low a X lt size).1⟩,
    gs.1,⟨G,⟨j,hj.1⟩,missed Z hw miss⟩,?_⟩
  rintro a lt X ⟨f,hf⟩
  obtain_dep ⟨u,hu⟩ := (one.2 a (one.1.mem lt)).mp lt
  exact (small_families Z hw power (ZF.exists_compositionInjection zf pairs hf hu)).2

theoremₛ ph_of_small_s (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (one : M.IsHartogsNumber pairs k w) (split : Values.SplitLeast_d pairs w k) :
    PAt_d pairs w k ∧ HAt_d pairs w k :=
  ph_of_cf_s Z hw power one split (ZFC.hartogs_regular_l pairs Z hw
    ⟨ZF.omega_cardinal_l pairs zf hw,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩ one)

end Characteristics

end InfinitaryCombinatorics.CountableSupport

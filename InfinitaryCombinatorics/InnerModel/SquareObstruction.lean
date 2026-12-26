import InfinitaryCombinatorics.InnerModel.ComparisonCapture
import InfinitaryCombinatorics.InnerModel.SingularSquare

/-! # A simultaneous obstruction at a singular successor

If square fails, the L-successor is strictly below the true successor.
Both maps at that index in the *same* two tables are nonconstructible.
There is a new subset of the cardinal in K. All these witnesses can
be captured together by comparison codes of arbitrarily high index.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.System
open InfinitaryCombinatorics.Jensen.Thinning InfinitaryCombinatorics.Jensen.Width
open YesMetaZFC.SetTheory.Ideal

section
variable (Z : M.Models ZF) {a b g : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "L" => innerModel Z
local_alias "W" => l_model_zf_l Z
local_alias "e" => (Subtype.val : L.Domain → M.Domain)

theoremₛ no_constructible_onto (oa : M.IsOrdinal a) (next : InnerNext_d k a b)
    (fn : M.IsSetFunctionFromTo (pairs Z) g a b)
    (onto : M.IsSetSurjectiveOnto (pairs Z) g a b) : ¬ L_d g := by
  intro lg
  let A : L.Domain := ⟨a, l_ordinal_l (ZF.models_kpi_l Z) oa⟩
  let B : L.Domain := ⟨b, l_ordinal_l (ZF.models_kpi_l Z) next.1⟩
  let G : L.Domain := ⟨g, lg⟩
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  have inner : Fn0_d A B G := by
    transferₛ from (fn0_of_function_l k fn) via (l_model_delta_l (ZF.models_kpi_l Z)) using [W.1]
  have surj : L.IsSetSurjectiveOnto (pairs W) G A B := by
    intro y yb
    obtain_dep ⟨x, xa, xy⟩ := onto y.val yb
    let u : L.Domain := ⟨x, l_transitive_l (ZF.models_kpi_l Z) A.property xa⟩
    exact ⟨u, xa, (transportEntry (ZF.modelsKP W) k e inj (full_inner Z) u y G).mpr xy⟩
  obtain_dep ⟨f, ab⟩ := ZFC.surjection_bound_l (pairs W) (l_model_zfc_l Z)
    (fn0_function_l (ZF.modelsKP W) inner) surj
  exact InnerNext_d.no_injection Z next f.val ((inner_injection_iff Z B A f).mp ab) f.property

end

section
variable (p : M.Models KP)

set_predicate DropWitness / dropWitness_m (w a t) in M using p, p.1, (kp_pair_l p) :=
  ⟪∃ H F G, LocalCharts(w,a,t,H,F,G) ∧
    (∃ X ∈ H, X ⊆ a ∧ ¬ l_sat_l(X)) ∧
    (∃ b ∈ t, a ∈ b ∧ InnerNext_d(a,b) ∧ InnerSystem_d(a,b) ∧
      Formula.satisfies_equinumerous_iff(b,a) ∧
      ∃ f ∈ H, ∃ g ∈ H, Formula.satisfies_orderedPairMem_iff(b,f,F) ∧
        Formula.satisfies_orderedPairMem_iff(b,g,G) ∧ ¬ l_sat_l(f) ∧ ¬ l_sat_l(g) ∧
        Formula.satisfies_isInjectionFromTo_iff(f,b,a) ∧
        Formula.satisfies_isFunctionFromTo_iff(g,a,b) ∧
        Formula.satisfies_isSurjectiveOnto_iff(g,a,b) ∧
        ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,f) →
          Formula.satisfies_orderedPairMem_iff(y,x,g)) ∧
    ∀ X d, KP.ord0_sat_l(d) → Captures(w,X,d)⟫

end

variable (Z : M.Models ZF) in
set_predicate SquareFailureLaw / squareFailureLaw_m () in M using (ZF.modelsKP Z), (pairs Z), Z, Z.1 :=
  ⟪∀ w a t, Formula.satisfies_isOmega_iff(w) →
    (Formula.satisfies_isCardinal_iff(a) ∧ ∃ ν ∈ a, Formula.satisfies_isCofinality_iff(ν,a)) →
    hartogs_sat_l(t,a) → ¬ square_sat(a,t) → DropWitness(w,a,t)⟫

section
variable (C : M.Models ZFC) {w : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z w
variable (hw : M.IsOmega w)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨w, dj_core_ordinal_l Z w (hw.isOrdinal k)⟩ : D.Domain)
include hw

theoremₛ region_subset {a t H X} (wa : M.mem w a) (reg : Dj_successor_region_d k w a t H)
    (cx : Dj_core_d k w X) (sub : M.MemberSubset X a) : M.mem X H := by
  obtain_dep ⟨b, u, A, rfl, rfl, rfl, cb, ht, hh⟩ := (dj_successor_region_l Z hw).mp reg
  have inf : D.IsInfiniteCardinal J o b :=
    ⟨cb, ZF.exists_inclusionInjection W J (cb.1.transitive o wa)⟩
  have regular := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) (dj_core_omega_l Z hw) inf ht
  have bu := (ht.2 b cb.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have bh := ZF.h_ordinal_l J W regular.isLimitOrdinal hh bu
  exact ZF.h_subsets_l J W regular.isLimitOrdinal hh bh ⟨X, cx⟩ (fun x hx => sub x.val hx)

theoremₛ drop_of_failure {a t : M.Domain} (no : ¬ Im_measurable_d Z)
    (sing : M.IsSingularCardinal I a) (ht : M.IsHartogsNumber I t a)
    (fail : ¬ Holds a t) : DropWitness k w a t := by
  obtain_dep ⟨H, F, G, charts⟩ := localCharts_of_singular C hw no sing ht
  have gap : ∃ X, Dj_core_d k w X ∧ M.MemberSubset X a ∧ ¬ L_d X := by
    apply Classical.byContradiction
    intro none
    have agree : CorePowerAgreement k w a := fun X cx sub =>
      Classical.byContradiction fun nl => none ⟨X, cx, sub, nl⟩
    exact fail (of_agreement Z sing.1.1 (localSquare_of_agreement C hw no sing ht agree).1)
  obtain_dep ⟨X, cx, sub, nx⟩ := gap
  have wa := dj_singular_uncountable_l Z hw sing
  refine ⟨H, F, G, charts, ⟨X, region_subset C hw wa charts.1 cx sub, sub, nx⟩, ?_,
    capture C hw ⟨X, cx, nx⟩⟩
  obtain_dep ⟨b, ab, next, sys, cases⟩ := outcome Z sing.1.1 ht
  rcases cases with eq | ⟨bt, size, nl⟩
  · exact (fail (of_agreement Z sing.1.1 (eq ▸ next))).elim
  · have rows := charts.2.2.2.2.2
    obtain_dep ⟨f, fh, bf, inj⟩ := chart_injection k rows bt
    obtain_dep ⟨g, gh, bg, fn, onto⟩ := chart_surjection k rows bt ⟨a, ab⟩
    exact ⟨b, bt, ab, next, sys, size, f, fh, g, gh, bf, bg, nl f inj,
      no_constructible_onto Z sing.1.1 next fn onto, inj, fn, onto, (rows.2.2.2 b g bg a ab).2 f bf⟩

end

def squareFailure : Sentence := ⟨squareFailureLaw_m, squareFailureLaw_m_freeClosed⟩

theoremₛ squareFailure_iff (Z : M.Models ZF) :
    M.SatisfiesSentence squareFailure ↔ SquareFailureLaw Z := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed squareFailure f).symm.trans
    (squareFailureLaw_sat_l Z (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ squareFailure_derives : Derives noMeasurableTheory squareFailure := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, no⟩ := models_iff.mp h
  apply (squareFailure_iff (ZFC.models_zf_l C)).mpr
  exact fun _ _ _ hw => drop_of_failure C hw no

theoremₛ squareFailure_lower_bound :
    Derives ZFC (implication (negated squareFailure) innerMeasurable) :=
  lowerBound squareFailure_derives

end InfinitaryCombinatorics.DoddJensen

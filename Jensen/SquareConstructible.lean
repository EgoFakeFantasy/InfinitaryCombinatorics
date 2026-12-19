import CondenseLevels

/-! # Jensen's square theorem in L

* `constructible` constructs a coherent short system in any model of ZF + V=L.
* `square_derives` gives the single universally quantified object theorem.
* `square_in_L_derives` gives its relativization over ZF.
* `ranked_in_L_derives` uses the YesMetaZFC order-type formulation.
* `weak_in_L_derives` gives the width-bounded version.

All ordinal and cardinal variables, including the successor of κ,
are quantified in the model in which the sequence is constructed.
The construction includes singular κ and ω.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}

open Fine
variable {ω κ θ : M.Domain}

theoremₛ constructible (Z : M.Models ZF) (vl : M.SatisfiesSentence Axioms.vl_axiom)
    (hw : M.IsOmega ω) (hk : M.IsInfiniteCardinal (pairs Z) ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) : Holds κ θ := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  have wk := (ZF.omega_cardinal_l (pairs Z) Z hw).eq_or_mem_of_cardinalLessOrEqual
    Z (pairs Z) hk.1 hk.2
  exact (cofinal_levels Z hw all).square (js_zfc_l Z vl) hw hk.1.1 (or_sub hk.1.1 wk) ht

theoremₛ square_models (h : M.Models ZFL) : M.SatisfiesSentence statement := by
  have Z : M.Models ZF := ⟨h.1,fun _ hs => h.2 _ (.zf hs)⟩
  exact (statement_iff Z).mpr fun _ _ _ => constructible Z (h.2 _ .constructible)

/-- ZF + V=L proves square at every infinite cardinal. -/
theoremₛ square_derives : Derives ZFL statement :=
  of_models (.zf .extensionality) fun _ => square_models

/-- ZF proves that L satisfies square at every infinite cardinal of L. -/
theoremₛ square_in_L_derives : Derives ZF (inL statement) :=
  in_L _ fun _ => square_models

def rankedStatement_m : Formula 1 0 :=
  .forallE <| .forallE <| .forallE <|
    .imp (Formula.isOmega (.bound 2)) <|
    .imp (Formula.isInfiniteCardinal kpair_convention_l (.bound 2) (.bound 1)) <|
    .imp (hartogs_m kpair_convention_l .newest (.bound 1)) (ranked_m (.bound 1) .newest)
derive_free_closed rankedStatement_m

def rankedStatement : Sentence := ⟨rankedStatement_m,rankedStatement_m_freeClosed⟩

theoremₛ ranked_models (h : M.Models ZFL) : M.SatisfiesSentence rankedStatement := by
  have Z : M.Models ZF := ⟨h.1,fun _ hs => h.2 _ (.zf hs)⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  change Formula.satisfies _ rankedStatement_m
  simp only [rankedStatement_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_isOmega_iff,Formula.satisfies_isInfiniteCardinal_iff (pairs Z) Z.1,
    hartogs_sat_l (pairs Z) Z.1,ranked_sat_l (pairs Z) Z.1]
  intro w k t hw hk ht
  exact (holds_iff_ranked Z hk.1.1 ht.1).mp ((statement_iff Z).mp (square_models h) w k t hw hk ht)

theoremₛ ranked_derives : Derives ZFL rankedStatement :=
  of_models (.zf .extensionality) fun _ => ranked_models

theoremₛ ranked_in_L_derives : Derives ZF (inL rankedStatement) :=
  in_L _ fun _ => ranked_models

def weakStatement_m : Formula 1 0 :=
  .forallE <| .forallE <| .forallE <|
    .imp (Formula.isOmega (.bound 2)) <|
    .imp (Formula.isInfiniteCardinal kpair_convention_l (.bound 2) (.bound 1)) <|
    .imp (hartogs_m kpair_convention_l .newest (.bound 1)) (weak_m (.bound 1) .newest)
derive_free_closed weakStatement_m

def weakStatement : Sentence := ⟨weakStatement_m,weakStatement_m_freeClosed⟩

theoremₛ weak_models (h : M.Models ZFL) : M.SatisfiesSentence weakStatement := by
  have Z : M.Models ZF := ⟨h.1,fun _ hs => h.2 _ (.zf hs)⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  change Formula.satisfies _ weakStatement_m
  simp only [weakStatement_m,weak_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_isOmega_iff,Formula.satisfies_isInfiniteCardinal_iff (pairs Z) Z.1,
    hartogs_sat_l (pairs Z) Z.1,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    limits_sat,families_sat Z]
  intro w k t hw hk ht
  obtain ⟨S,lim,F,sq⟩ := (statement_iff Z).mp (square_models h) w k t hw hk ht
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨_,hi⟩ := hk.2
  obtain ⟨x,hx,_⟩ := hi.1.2.2 z hz
  exact ⟨S,lim,weak_of_square Z ⟨x,hx⟩ sq⟩

theoremₛ weak_derives : Derives ZFL weakStatement :=
  of_models (.zf .extensionality) fun _ => weak_models

theoremₛ weak_in_L_derives : Derives ZF (inL weakStatement) :=
  in_L _ fun _ => weak_models

end InfinitaryCombinatorics.Jensen.Square

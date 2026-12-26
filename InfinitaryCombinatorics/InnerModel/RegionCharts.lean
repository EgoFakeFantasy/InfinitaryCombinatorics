import YesMetaZFC.SetTheory.HereditaryFunction
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # Simultaneous enumerations below a successor

Both tables live in the model where the successor is calculated. The tables
need not themselves be hereditarily small. Every proper initial segment
and every row is in H. The zeroth row has an injection, and only nonempty
ordinals are asserted to have a surjection.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}


section
variable (p : M.Models KP)

set_predicate ChartReturns / chartReturns_m (a F b g) in M using (kp_pair_l p) :=
  ⟪∀ z ∈ b, Formula.satisfies_isFunctionFromTo_iff(g,a,b) ∧
    ∀ f, Formula.satisfies_orderedPairMem_iff(b,f,F) →
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,f) →
      Formula.satisfies_orderedPairMem_iff(y,x,g)⟫

set_predicate ChartTable / chartTable_m (t H F) in M using (kp_pair_l p) :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(F,t,H) ∧
    ∀ b ∈ t, ∃ P ∈ H, Formula.satisfies_isRestriction_iff(P,F,b)⟫

set_predicate RegionCharts / regionCharts_m (a t H F G) in M using p, (kp_pair_l p), p.1 :=
  ⟪ChartTable(t,H,F) ∧ ChartTable(t,H,G) ∧
    (∀ b f, Formula.satisfies_orderedPairMem_iff(b,f,F) →
      Formula.satisfies_isInjectionFromTo_iff(f,b,a)) ∧
    ∀ b g, Formula.satisfies_orderedPairMem_iff(b,g,G) → ChartReturns(a,F,b,g)⟫

end

section
variable (p : M.Models KP)
local_alias "I" => kp_pair_l p
variable {a t H F G b : M.Domain}

theoremₛ chart_injection (family : RegionCharts p a t H F G) (bt : M.mem b t) :
    ∃ f, M.mem f H ∧ M.PairMember I b f F ∧ M.IsSetInjectionFromTo I f b a := by
  obtain_dep ⟨f, fh, bf⟩ := family.1.1.2.2 b bt
  exact ⟨f, fh, bf, family.2.2.1 b f bf⟩

theoremₛ chart_surjection (family : RegionCharts p a t H F G)
    (bt : M.mem b t) (ne : ∃ z, M.mem z b) :
    ∃ g, M.mem g H ∧ M.PairMember I b g G ∧ M.IsSetFunctionFromTo I g a b ∧
      M.IsSetSurjectiveOnto I g a b := by
  obtain_dep ⟨z, zb⟩ := ne
  obtain_dep ⟨f, _, bf, inj⟩ := chart_injection p family bt
  obtain_dep ⟨g, gh, bg⟩ := family.2.1.1.2.2 b bt
  obtain_dep ⟨fn, back⟩ := family.2.2.2 b g bg z zb
  refine ⟨g, gh, bg, fn, fun x xb => ?_⟩
  obtain_dep ⟨y, ya, xy⟩ := inj.1.2.2 x xb
  exact ⟨y, ya, back f bf x y xy⟩

end

section
variable (C : M.Models ZFC) {w a t H : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega w) (reg : M.IsRegularCardinal I t)
  (wt : M.mem w t) (hh : H_d I t H)
include hw reg wt hh

theoremₛ region_function {b c f : M.Domain}
    (bt : M.mem b t) (ct : M.mem c t) (fn : M.IsSetFunctionFromTo I f b c) :
    M.mem f H := by
  have mem {x} := ZF.h_ordinal_l I Z (α := x) reg.isLimitOrdinal hh
  refine ZFC.h_function_l C hw reg wt hh (mem bt) ⟨fn.1, fn.2.1, ?_⟩
  intro x xb
  obtain_dep ⟨y, yc, xy⟩ := fn.2.2 x xb
  exact ⟨y, mem (reg.isCardinal.1.transitive _ ct y yc), xy⟩

theoremₛ region_restrictions {F : M.Domain} (fn : M.IsSetFunctionFromTo I F t H) :
    ChartTable k t H F := by
  refine ⟨fn, fun b bt => ?_⟩
  obtainₛ P, cut := ⟪F ↾ b⟫ using I
  have mem := ZF.h_ordinal_l I Z reg.isLimitOrdinal hh bt
  exact ⟨P, ZFC.h_function_l C hw reg wt hh mem
    (cut.isSetFunctionFromTo fn (reg.isCardinal.1.transitive _ bt)), cut⟩

/-- Choose the injections first. Uniformize the retractions *over that
same function*, including a harmless value at the empty ordinal. -/
theoremₛ region_charts (ca : M.IsCardinal I a) (ht : M.IsHartogsNumber I t a) :
    ∃ F G, RegionCharts k a t H F G := by
  have at' := (ht.2 a ca.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  let φ : BinarySchema 1 :=
    {code := closedₛ Formula.isInjectionFromTo kpair_convention_l .newest (.bound 1) (.bound 2)}
  let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  have read b f : φ.denote ρ b f ↔ M.IsSetInjectionFromTo I f b a :=
    readₛ Formula.satisfies_isInjectionFromTo_iff I Z.1 ((ρ.push b).push f) .newest (.bound 1) (.bound 2)
  obtain_dep ⟨F, ff, spec⟩ := ZFC.uniformize_formula_l I C φ ρ (X := t) (Y := H) (by
    intro b bt
    obtain_dep ⟨f, inj⟩ := (ht.2 b (ht.1.mem bt)).mp bt
    exact ⟨f, region_function C hw reg wt hh bt at' inj.1, (read b f).mpr inj⟩)
  have row b f bf := (read b f).mp (spec b f bf)
  let ψ : BinarySchema 2 := {code := closedₛ chartReturns_m (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := ρ.push F
  have back b g : ψ.denote η b g ↔ ChartReturns k a F b g :=
    readₛ chartReturns_sat_l k Z.1 ((η.push b).push g) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G, gf, rets⟩ := ZFC.uniformize_formula_l I C ψ η (X := t) (Y := H) (by
    intro b bt
    obtain_dep ⟨f, fh, bf⟩ := ff.2.2 b bt
    by_cases ne : ∃ z, M.mem z b
    · obtain_dep ⟨z, zb⟩ := ne
      obtain_dep ⟨g, gn, ret⟩ := ZF.injection_retract_l I Z (row b f bf) (fun _ h => h) zb
      refine ⟨g, region_function C hw reg wt hh at' bt gn,
        (back b g).mpr (fun _ _ => ⟨gn, fun f' bf' x y xy => ?_⟩)⟩
      exact ret x y ((ff.1.2 b f' f bf' bf) ▸ xy)
    · exact ⟨f, fh, (back b f).mpr (fun z zb => (ne ⟨z, zb⟩).elim)⟩)
  exact ⟨F, G, region_restrictions C hw reg wt hh ff, region_restrictions C hw reg wt hh gf,
    row, fun b g bg => (back b g).mp (rets b g bg)⟩

end

end InfinitaryCombinatorics.DoddJensen

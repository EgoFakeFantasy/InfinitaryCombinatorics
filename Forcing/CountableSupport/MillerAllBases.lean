import AllGenerics
import BasePreservation
import MillerIterationValues

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω b δ F K γ D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

namespace Miller

variable {ρ : Env M 0}
local_alias "iter" => Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K

/-- Countable-support preservation of a P-point base for any proper
history with preservation across adjacent rows. The fusion at limits
depends on all earlier generics and is independent of the iterand. -/
theorem pbase_all_for {X} {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (base : PBase_d pairs ω X)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (step : ∀ i j C S B R, M.SuccessorOf i j → Entry_d M j C F → Entry_d M j S K →
      Entry_d M i B F → Entry_d M i R K → ∀ G, Generic_d M B R B G →
      CheckedAt Z (fun _ C => PBase_d (pairing C)) ω X b C S (fun p => M.mem p C ∧ G p) →
      CheckedAt Z (fun _ C => PBase_d (pairing C)) ω X b B R G)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z (fun _ C => PBase_d (pairing C)) ω X b D V U := by
  have ord i B (hb : Entry_d M i B F) :=
    it.1.conditions.1.mem ((it.1.conditions.2.2 i).mpr ⟨B, hb⟩)
  have advance i B R (hb : Entry_d M i B F) (hr : Entry_d M i R K)
      (ih : AllBefore Z (fun _ C => PBase_d (pairing C)) ω X b F K i)
      G (g : Generic_d M B R B G) :
      CheckedAt Z (fun _ C => PBase_d (pairing C)) ω X b B R G := by
    have row := it.1.stages i B R hb hr
    have prev : Before Z (fun _ C => PBase_d (pairing C)) ω X b F K G i := by
      intro j ji C S hc hs
      exact ih j ji C S hc hs _ (prefix_generic Z (it.1.stages j C S hc hs).order row.order
        (it.1.links j i C S B R hc hs hb hr ((ord i B hb).transitive.memberSubset ji)) g)
    rcases (ord i B hb).classify Z.1 with zero | ⟨j, _, h⟩ | lim
    · exact checked_zero Z _ (pBase_m (.bound 1) .newest)
        (fun _ C η => pBase_sat_l (pairing C) C.1 η (.bound 1) .newest) zero row g base
    · obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z it.1 hb h.predecessor_mem
      exact step i j C S B R h hc hs hb hr G g (prev j h.predecessor_mem C S hc hs)
    by_cases cf : M.IsCofinality pairs ω i
    · have step := RowQuotient.base_steps Z enum onto hw base rule pr it cf hb hr ih
      have proper := row_iteration_proper_l Z hw rule pr it i B R hb hr
      obtain_dep ⟨p, gp⟩ := g.inhabited
      have gb := g.upward p b gp row.base (row.top p (g.proper p gp).1)
      have ez := preserves_zfc_l row.order Z g
      obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf g gb
      exact ⟨ez, e, chk, pbase_of_decisions Z hw base row.order proper g gb ez e chk full inj
        (RowQuotient.decisions_of_serial Z hw rule it lim hb hr enum onto
          (fun Y hy => (base.1 Y hy).1) step g e chk)⟩
    exact pbase_limit_bounded Z hw rule pr it (bounded_limit_of_not_omega Z hw lim cf) hb hr g base
      (Before.cofinal Z _ it.1 hb prev)
  apply advance γ D V hd hv _ U gen
  exact checked_all_induction Z _ (pBase_m (.bound 1) .newest)
    (fun _ C η => pBase_sat_l (pairing C) C.1 η (.bound 1) .newest) enum onto
    (pBase_m_freeClosed _ _ rfl rfl) it.1 (ord γ D hd) hd hv (fun i _ => advance i)

/-- Miller preservation at every internal length. No preservation
hypothesis on the strict prefixes remains in the conclusion. -/
theorem pbase_all {X} (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (it : iter) (base : PBase_d pairs ω X)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z (fun _ C => PBase_d (pairing C)) ω X b D V U := by
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  exact pbase_all_for Z enum onto hw base rule pr it
    (fun _ _ _ _ _ _ h hc hs hb hr _ g => pbase_successor Z hw it h hc hs hb hr g)
    hd hv gen

end Miller

end InfinitaryCombinatorics.CountableSupport

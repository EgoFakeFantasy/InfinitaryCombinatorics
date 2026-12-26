import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Width
import InfinitaryCombinatorics.InnerModel.Lists.TerminalObstruction

/-! # Enlarge a single root table by all comparison readings

Each index above χ comes with one actual level containing a surjection
from χ. All codes from that level are accepted in the same row. The
original root entries are retained for the earlier comparison cases.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (I : kpair_convention_l.Interpretation M) (l : M.Models KP)

set_predicate Accepts / accepts_m (χ μ F ρ ξ P) in M using I,l,l.1 :=
  ⟪∃ a X, Formula.satisfies_isOrdinal_iff(a) ∧ Ja_value_d(F,a,X) ∧
    (∃ g ∈ X, Formula.satisfies_isFunctionFromTo_iff(g,χ,ξ) ∧
      Formula.satisfies_isSurjectiveOnto_iff(g,χ,ξ)) ∧
    ∀ B, B ⊆ ξ → ∀ l ∈ χ, ∀ z ∈ X, TraceCode(ρ,μ,ξ,l,B,z) → B ∈ P⟫

set_predicate BoardRow / boardRow_m (χ μ F ρ A ξ P) in M using I,l,l.1 :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(P,χ) ∧
    (∀ B, rd_entry0_sat_l(ξ,B,A) → B ⊆ P) ∧ (χ ∈ ξ → Accepts(χ,μ,F,ρ,ξ,P))⟫

set_predicate TraceBoard / traceBoard_m (χ μ F ρ A Q) in M using I,l,l.1 :=
  ⟪(∃ S, Formula.satisfies_isFunctionFromTo_iff(Q,μ,S)) ∧
    ∀ ξ P, rd_entry0_sat_l(ξ,P,Q) → BoardRow(χ,μ,F,ρ,A,ξ,P)⟫

end
variable {w χ μ ν r F H J R T Γ ρ ξ β B A P Q s a X d D : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z


variable (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
  (next : M.IsHartogsNumber I μ χ) (club : Oc_club_filter_d μ F)
  (succ : M.SuccessorOf ρ χ) (rows : RegionCharts k χ μ H J R)
  (arch : ArchiveTable k w χ μ r F J R T Γ) (root : RootTable k w χ μ r A)
include hw inf next club succ rows arch root

theoremₛ board_row (xm : M.mem ξ μ) : ∃ P, BoardRow I χ μ F ρ A ξ P := by
  haveₛ⟨_,fn⟩ := root.1
  haveₛ⟨B,_,xb⟩ := fn.2.2 ξ xm
  have small := (root.2 ξ B xb).2.1
  by_cases cx : M.mem χ ξ
  · haveₛ⟨_,_,row⟩ := arch.at_index C xm
    haveₛ⟨s,d,a,Y,L,short,xd,h,_,⟨g,gy,xg⟩,env,_⟩ := row.2 cx
    haveₛ⟨_,_,_,tag,ux,it⟩ := h.2.2
    have stage := comparison_stage C hw inf next club
    have dm := (terminal_law C w μ d _ _ Y _ hw stage.1 stage.2.1 ux it).1
    have od := next.1.mem dm
    have sd : M.MemberSubset ρ d := by
      intro z zr
      have zx : M.mem z ξ := ((succ z).mp zr).elim ((next.1.mem xm).transitive χ cx z)
        (fun e => Z.1.eq_of_same_members z χ e ▸ cx)
      exact od.transitive ξ xd z zx
    have sl := env.2.2 s short a h.1 (fun _ t => t)
    have sub := env.1 _ (rd_triple_mem_l tag env.1 sl).2.1
    haveₛ⟨_,ij⟩ := ZF.exists_inclusionInjection Z I sub
    haveₛ⟨_,jk⟩ := env.2.1
    have size := ZF.exists_compositionInjection Z I ij jk
    haveₛ⟨W,sz,read⟩ := trace_width C hw inf stage.1 stage.2.1 ux size it dm sd
      (od.transitive _ (od.transitive ξ xd χ cx)) (od.transitive _ xd)
    obtainₛ P,un := ⟪B ∪ W⟫
    haveₛ⟨g',_,xg',fg,onto⟩ := chart_surjection k rows xm ⟨χ,cx⟩
    obtain rfl := rows.2.1.1.1.2 ξ g g' xg xg'
    refine ⟨P,ZF.infinite_union_two_l I Z hw inf small sz un,?_,fun _ =>
      ⟨a,Y,(h.1.level_l Z).1,h.2.1,⟨g,gy,fg,onto⟩,?_⟩⟩
    · intro B' xb'
      obtain rfl := fn.1.2 _ _ _ xb xb'
      exact fun _ h => (un _).mpr (.inl h)
    intro D dx l lc z zy code
    exact (un _).mpr (.inr ((read _).mpr ⟨dx,l,lc,z,zy,code⟩))
  refine ⟨B,small,?_,fun h => (cx h).elim⟩
  intro B' xb'
  obtain rfl := fn.1.2 _ _ _ xb xb'
  exact fun _ h => h

theoremₛ trace_board : ∃ Q, TraceBoard I χ μ F ρ A Q := by
  let φ : BinarySchema 5 := ⟨closedₛ boardRow_m (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let η := (⟨fun _ => χ,fun _ => χ⟩ : Env M 1).push μ |>.push F |>.push ρ |>.push A
  have read ξ P : φ.denote η ξ P ↔ BoardRow I χ μ F ρ A ξ P := readₛ boardRow_sat_l I k ..
  haveₛ⟨S,Q,fn,pick⟩ := ZFC.collect_choice_l I C φ η μ (by
    intro ξ xm
    haveₛ⟨P,h⟩ := board_row C hw inf next club succ rows arch root xm
    exact ⟨P,(read ξ P).mpr h⟩)
  exact ⟨Q,⟨S,fn⟩,fun ξ P e => (read ξ P).mp (pick _ _ e)⟩

end InfinitaryCombinatorics.DoddJensen.Guessing

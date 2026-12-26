import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerGenerate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNumberClub

/-! # One small accepting row below each numbered ordinal

A surjection gives the row deadline. Only codes from that proper initial
level are counted. The same width lemma serves the comparison and bounded cases.
满射给出登记截止层。只数该真初段内的码，沿用单测度分支的宽度估计。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (k : M.Models KP)
local_alias "I" => kp_pair_l k
set_predicate PowerRow / powerRow_m (χ s A ξ O) in M using k,I,k.1 :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(O,χ) ∧ (χ ∈ ξ → Accepts(χ,χ,A,s,ξ,O))⟫

set_predicate PowerBoard / powerBoard_m (χ μ s A Q) in M using k,I,k.1 :=
  ⟪(∃ S, Formula.satisfies_isFunctionFromTo_iff(Q,μ,S)) ∧
    ∀ ξ O, Formula.satisfies_orderedPairMem_iff(ξ,O,Q) → PowerRow(χ,s,A,ξ,O)⟫
end


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
  (next : M.IsHartogsNumber I μ χ) (lev : Ja_value_d A μ Y) (num : Ra_local_size_d χ μ Y)
include C hw inf next lev num

theoremₛ power_row (s : M.Domain) (xm : M.mem ξ μ) : ∃ O, PowerRow k χ s A ξ O := by
  by_cases cx : M.mem χ ξ
  · have reg := ZFC.hartogs_regular_l I C hw inf next
    haveₛ⟨f,fy,ij⟩ := num _ xm
    have xy := ja_value_ordinals_l K₀ next.1 lev _ xm
    have cy := ja_value_trans_l K₀ lev _ xy _ cx
    haveₛ⟨g,gy,fn,onto,_⟩ := ja_retract_l Z next.1 lev cy xy ⟨χ,cx⟩ fy ((co_inj0_iff_l k).mp ij)
    haveₛ⟨t,tm,T,lt,gt⟩ := (ja_limit_l K₀ reg.isLimitOrdinal lev g).mp gy
    have ot := next.1.mem tm
    have small := ja_cardinal_bound_l Z hw inf ot lt ((next.2 t ot).mp tm)
    haveₛ⟨O,size,read⟩ := trace_width_of_basis C hw inf (s := s) (μ := χ) (ξ := ξ)
      (T := T) small (fun _ _ _ h => h)
    exact ⟨O,size,fun _ => ⟨t,T,ot,lt,⟨g,gt,fn,onto⟩,fun B sub l lc z zt code =>
      (read B).mpr ⟨sub,l,lc,z,zt,code⟩⟩⟩
  exact ⟨χ,ZF.exists_inclusionInjection Z I (fun _ h => h),fun h => (cx h).elim⟩

theoremₛ power_board (s : M.Domain) : ∃ Q, PowerBoard k χ μ s A Q := by
  let φ : BinarySchema 3 := ⟨closedₛ powerRow_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let η := (⟨fun _ => χ,fun _ => χ⟩ : Env M 1).push s |>.push A
  have read ξ O : φ.denote η ξ O ↔ PowerRow k χ s A ξ O := readₛ powerRow_sat_l k ..
  haveₛ⟨S,Q,fn,pick⟩ := ZFC.collect_choice_l I C φ η μ (by
    intro ξ xm
    haveₛ⟨O,h⟩ := power_row C hw inf next lev num s xm
    exact ⟨O,(read ξ O).mpr h⟩)
  exact ⟨Q,⟨S,fn⟩,fun ξ O e => (read ξ O).mp (pick ξ O e)⟩

end InfinitaryCombinatorics.DoddJensen.Guessing

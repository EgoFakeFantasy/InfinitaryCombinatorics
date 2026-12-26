import InfinitaryCombinatorics.InnerModel.Guessing.Bounded
import SquareTrace

/-! # Proper bounded pieces and simultaneous countable covers

The rank map and its restriction are sets in the given model. In
particular the argument also applies to a nonstandard internal ω.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w κ θ X P Y : M.Domain}

theoremₛ equi_le (e : M.Equinumerous I X Y) : M.CardinalLessOrEqual I X Y := by
  obtain_dep ⟨_,h⟩ := e
  exact ⟨_,h.1⟩

theoremₛ subset_le (s : M.MemberSubset X Y) : M.CardinalLessOrEqual I X Y :=
  ZF.exists_inclusionInjection Z I s

/-- Take the first θ elements of a subset of an ordinal. -/
theoremₛ first_piece (ko : M.IsOrdinal κ) (ot : M.IsOrdinal θ)
    (sub : M.MemberSubset X κ) (large : ¬ M.CardinalLessOrEqual I X θ) :
    ∃ a, M.mem a X ∧ ∃ B, M.MemberSubset B X ∧ M.MemberSubset B a ∧ M.Equinumerous I B θ := by
  obtain_dep ⟨τ,r,rank⟩ := or_subset_rank_l I Z ko sub
  have xt : M.CardinalLessOrEqual I X τ := ⟨r,rank.2.1.1⟩
  have lt : M.mem θ τ := by
    rcases KP.ordinal_trichotomy_l k ot rank.1 with e | h | h
    · exact (large (e.symm ▸ xt)).elim
    · exact h
    exact (large (transLE C xt (subset_le C (ot.transitive τ h)))).elim
  obtain_dep ⟨a,ax,ar⟩ := rank.2.1.2 θ lt
  obtainₛ B, cut := ⟪x ∈ X | x ∈ a⟫ via Z
  have bx : M.MemberSubset B X := fun x h => ((cut x).mp h).1
  have ba : M.MemberSubset B a := fun x h => ((cut x).mp h).2
  have ao := ko.mem (sub a ax)
  obtain_dep ⟨σ,s,small⟩ := or_subset_rank_l I Z ao ba
  have eq := Jensen.Square.rank_trace Z ao rank small cut ar
  exact ⟨a,ax,B,bx,ba,eq ▸ (show M.Equinumerous I B σ from ⟨s,small.2.1⟩)⟩

/-- Collect a family that covers every *bounded* countable request.
At a singular cardinal of countable cofinality this is all we need. -/
theoremₛ bounded_family (law : CountableLaw I) (hw : M.IsOmega w)
    (ck : M.IsUncountableCardinal I w κ) :
    ∃ P, M.CardinalLessOrEqual I P κ ∧
      (∀ Y, M.mem Y P → M.MemberSubset Y κ ∧ M.CardinalLessOrEqual I Y w) ∧
      ∀ a, M.mem a κ → ∀ X, M.MemberSubset X a → M.CardinalLessOrEqual I X w →
        ∃ Y, M.mem Y P ∧ M.MemberSubset X Y := by
  let φ : BinarySchema 2 :=
    ⟨closedₛ blockFamily_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases w (fun _ => κ), fun _ => w⟩
  have read a B : φ.denote ρ a B ↔ BlockFamily I a w κ B := readₛ blockFamily_sat_l I Z.1 ..
  obtain_dep ⟨_,f,fn,pick⟩ := ZFC.collect_choice_l I C φ ρ κ (by
    intro a ak
    obtain_dep ⟨B,cov⟩ := blocks_below C law hw ck ak
    exact ⟨B,(read a B).mpr cov⟩)
  obtainₛ R, ran := ⟪ranₛ(f)⟫ via Z, fn
  obtainₛ P, un := ⟪⋃R⟫ via Z
  have chosen a B (h : M.PairMember I a B f) := (read a B).mp (pick a B h)
  have inf : M.IsInfiniteCardinal I w κ :=
    ⟨ck.1,subset_le C (ck.1.1.transitive w ck.2)⟩
  have count := ZF.range_size_l I Z ck.1.1 (subset_le C (fun _ h => h)) fn ran
  refine ⟨P,ZFC.infinite_union_l I C hw inf count un ?_,?_,?_⟩
  · intro B m
    obtain_dep ⟨a,e⟩ := (ran B).mp m
    exact (chosen a B e).1
  · intro Y m
    obtain_dep ⟨B,br,yb⟩ := (un Y).mp m
    obtain_dep ⟨a,e⟩ := (ran B).mp br
    obtain ⟨ya,small⟩ := (chosen a B e).2.1 Y yb
    exact ⟨fun x hx => ck.1.1.transitive a (fn.input_mem_of_pairMember e) x (ya x hx),small⟩
  intro a ak X xa size
  obtain_dep ⟨B,_,e⟩ := fn.2.2 a ak
  obtain_dep ⟨Y,yb,xy⟩ := (chosen a B e).2.2 X xa size
  exact ⟨Y,(un Y).mpr ⟨B,(ran B).mpr ⟨a,e⟩,yb⟩,xy⟩

end InfinitaryCombinatorics.DoddJensen.Guessing

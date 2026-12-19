import MorassChartSelection

/-! # Rows away from the last cardinal interval

Pass to a smaller uncountable regular cardinal above the row index
whenever possible. One fixed μ handles all remaining indices.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ Base.intervals (base : Base Z ω κ) :
    ∃ μ, M.mem μ κ ∧ ∀ i, M.mem i κ →
      M.CardinalLessOrEqual (pairs Z) i μ ∨
        ∃ ν, M.mem i ν ∧ M.mem ν κ ∧ Base Z ω ν := by
  classical
  by_cases h : ∃ μ, M.mem μ κ ∧ M.IsHartogsNumber (pairs Z) κ μ
  · obtain ⟨μ,m,t⟩ := h
    exact ⟨μ,m,fun i ik => .inl ((t.2 i (base.ord.mem ik)).mp ik)⟩
  refine ⟨ω,base.wk,?_⟩
  intro i ik
  obtain ⟨μ,m,inf,ci,cw⟩ := ZF.common_cardinal_l (pairs Z) Z base.ord base.wk ik base.wk
  obtain ⟨ν,t⟩ := ZF.exists_hartogsNumber Z (pairs Z) μ
  have nk : M.mem ν κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) t.1 base.ord with rfl|l|l
    · exact (h ⟨μ,m,t⟩).elim
    · exact l
    exact ((few_mem Z m).strict base.reg.isCardinal ((t.2 _ base.ord).mp l)).elim
  exact .inr ⟨ν,(t.2 _ (base.ord.mem ik)).mpr ci,nk,base.choice,base.hw,
    (t.2 _ (base.ord.mem base.wk)).mpr cw,ZFC.hartogs_regular_l (pairs Z) base.choice base.hw inf t⟩

theoremₛ LabelRow_d.small_domain (a : LabelRow_d θ κ U B E P β i u F)
    (ko : M.IsOrdinal κ) (good : RegularLevel Z ω U L B W E)
    (base : Base Z ω ν) (low : M.mem i ν) : M.mem u ν := by
  obtain ⟨X,⟨p,e,h⟩,_,chart,_⟩ := a
  obtain ⟨q,fq,d⟩ := label_parameters Z base.hw κ P β
  obtain rfl := Z.1.eq_of_same_members p q fun x => (e x).trans (d x).symm
  have spec : SparseBasis Z ω U B W E := ⟨good.toBasis,good.sparseBase,good.sparseTop⟩
  have small := spec.small_hull base (few_mem Z low) fq fq h
  have arr := chart.2.1
  have o := ko.mem chart.1
  have inside {x y} (m : Rd_entry_d x y F) : M.mem y X :=
    ((chart.2.2 y).mp ⟨x,m⟩).1
  have fn : Fn0_d u X F := by
    refine ⟨?_,?_,fun _ _ _ _ _ _ a b => arr.eq a b⟩
    · intro w m
      obtain ⟨x,xu,y,_,k⟩ := arr.fn.1 _ m
      exact ⟨x,xu,y,inside (show Rd_entry_d x y F from ⟨w,k,m⟩),k⟩
    intro x m
    obtain ⟨y,r⟩ := arr.get m
    exact ⟨y,inside r,r⟩
  have size : M.CardinalLessOrEqual (pairs Z) u X :=
    ⟨F,fn0_function_l (ZF.modelsKP Z) fn,fun _ _ _ a b => arr.inj Z o a b⟩
  exact (small.subsize size).below base.reg.isCardinal o

end InfinitaryCombinatorics.Jensen.Morass

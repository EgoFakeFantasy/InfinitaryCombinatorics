import StrongGuessMeets
import YesMetaZFC.SetTheory.Card.Cofinality.Existence

/-! # Internal parameters at a singular cardinal

A cofinal sequence has length μ = cf κ. Its range will serve
both as a sparse set of ranks and as the list of required lengths.
Above each length we can find a regular cardinal below κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


structure Sparse (Z : M.Models ZF) (κ μ P f : M.Domain) : Prop where
  cf : M.IsCofinality (pairs Z) μ κ
  seq : M.IsCofinalOrdinalSequence (pairs Z) f μ κ
  ran : M.IsRangeOf (pairs Z) P f

theoremₛ Context.sparse (ctx : Context Z ω κ θ) (n : ¬ M.IsRegularCardinal (pairs Z) κ) :
    ∃ μ P f, M.mem μ κ ∧ Sparse Z κ μ P f := by
  let I := pairs Z
  obtain ⟨μ,cf⟩ := ZF.cofinality_exists_l I Z ctx.lim
  obtain ⟨f,s⟩ := cf.hasCofinalSequence
  obtain ⟨P,p,_⟩ := s.isLimit.2.2
  rcases cf.2.2 κ (ctx.lim.hasCofinalOrdinalSequence_self Z I) with rfl|m
  · exact (n cf).elim
  exact ⟨μ,P,f,m,cf,s,p⟩

namespace Sparse
variable (sparse : Sparse Z κ μ P f)
include sparse

theoremₛ fn : M.IsSetFunctionFromTo (pairs Z) f μ κ := sparse.seq.isSetFunctionFromTo

theoremₛ sub : M.MemberSubset P κ := (sparse.seq.range_isCofinalSubset Z.1 sparse.ran).2.1

theoremₛ co : Oc_acc_d P κ := by
  have above (x) (xk : M.mem x κ) : ∃ y, M.mem y κ ∧ M.mem x y ∧ M.mem y P :=
    (((sparse.seq.range_isCofinalSubset Z.1 sparse.ran).2.2 x).mp xk).imp
      fun y h => ⟨sparse.sub _ h.1,h.2,h.1⟩
  obtain ⟨_,m⟩ := sparse.seq.isLimitOrdinal.2.1
  exact ⟨(above _ m).imp fun _ h => ⟨h.1,h.2.2⟩,above⟩

theoremₛ size : M.CardinalLessOrEqual (pairs Z) P μ := by
  let I := pairs Z
  obtainₛ G, g, read := ⟪x ∈ P ↦ i ∈ μ | rd_entry0_sat_l(i,x,f)⟫ using I
  case total => exact fun _ m => (sparse.ran _).mp m
  case unique =>
    intro x _ i j e h
    have a := sparse.fn.input_mem_of_pairMember e
    have b := sparse.fn.input_mem_of_pairMember h
    rcases sparse.cf.isCardinal.1.compare_eq_l Z.1 a b with d|l|l
    · exact d
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) x (sparse.seq.isIncreasing.2 i a j b l x x e h)).elim
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) x (sparse.seq.isIncreasing.2 j b i a l x x h e)).elim
  case bound => exact fun _ _ _ e => sparse.fn.input_mem_of_pairMember e
  exact ⟨G,g,fun _ _ _ e h => sparse.fn.1.2 _ _ _ ((read _ _).mp e).2 ((read _ _).mp h).2⟩

theoremₛ above (ctx : Context Z ω κ θ) (mk : M.mem μ κ) (ik : M.mem i κ) :
    ∃ ν, M.mem ν κ ∧ M.IsRegularCardinal (pairs Z) ν ∧ M.mem ω ν ∧ M.mem μ ν ∧ M.mem i ν := by
  let I := pairs Z
  obtain ⟨a,ak,inf,p,q⟩ := ZF.common_cardinal_l I Z ctx.kc.1 ctx.wk mk ik
  obtain ⟨ν,h⟩ := ZF.exists_hartogsNumber Z I a
  have reg := ZFC.hartogs_regular_l I ctx.choice ctx.hw inf h
  have vk : M.mem ν κ := by
    rcases (hartogs_successor Z inf.1 h).2.2 κ ctx.kc ak with e|l
    · have sg : M.IsSingularCardinal I κ := ⟨ctx.kc,μ,mk,sparse.cf⟩
      exact (sg.not_regular (e ▸ reg)).elim
    exact l
  exact ⟨ν,vk,reg,(h.2 ω (ctx.kc.1.mem ctx.wk)).mpr inf.2,
    (h.2 μ sparse.cf.isCardinal.1).mpr p,(h.2 i (ctx.kc.1.mem ik)).mpr q⟩

end Sparse

end InfinitaryCombinatorics.Jensen.StrongGuessing

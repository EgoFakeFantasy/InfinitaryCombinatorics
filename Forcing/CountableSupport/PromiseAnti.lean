import PromiseTrace
import NarrowSlots
import AntiHigh

/-! Limits of ranked slaloms respect the exact identity width at every coordinate. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem.Limit
open FilterZF
variable {w X N b B A T s t m p q f g i j a k n y v u r Y F G H J L U E P S : M.Domain}
variable {C R : BinarySchema 1}

/-- Every finite test of the limit slot fits into one actual slot.
The small-subsets lemma converts these tests into an internal injection
of the whole slot into i, including when i is zero. -/
theoremₛ slot_size (hw : M.IsOmega w) (filter : Free pairs w U)
    (ranked : Ranked pairs antiStemTest w A m s J L) (hi : M.mem i w)
    (sub : ∀ y, M.mem y X → LimitValue_d M avoidTest w L U a i y) :
    M.CardinalLessOrEqual pairs X i := by
  apply WidthCoding.small_of_finite_subsets Z hw hi
  intro D dx fin
  by_cases any : ∃ y, M.mem y D
  · obtain_dep ⟨F,ok,f,hf,test⟩ := reflect Z hw filter ranked hi fin any
      (fun y hy => sub y (dx y hy))
    obtain_dep ⟨_,_,fn,width⟩ := ((anti_read Z w s F).mp ok).2.2 f hf
    obtain_dep ⟨B,_,ib⟩ := fn.2.2 i hi
    have inside : M.MemberSubset D B := by
      intro y hy
      obtain_dep ⟨x,xy,bad⟩ := test y hy
      apply Classical.byContradiction
      intro no
      apply bad
      apply (avoid_read Z w x f).mpr
      intro j _ z W xz jw
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy xz
      exact (fn.1.2 i B W ib jw) ▸ no
    obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs inside
    obtain_dep ⟨l,hl⟩ := width i B ib
    exact ZF.exists_compositionInjection zf pairs hj hl
  exact ZF.exists_inclusionInjection zf pairs (fun y hy => (any ⟨y,hy⟩).elim)

variable (M : Structure.{u}) in
private set_predicate Values_d / values_m (w L U a i B) in M :=
  ⟪∀ y, y ∈ B ↔ y ∈ w ∧ limitValue_sat_l[avoidTest] (w,L,U,a,i,y)⟫

/-- The exact slotwise limit at a single rank. -/
theoremₛ anti_promise (hw : M.IsOmega w) (filter : Free pairs w U)
    (ranked : Ranked pairs antiStemTest w A m s J L) (a : M.Domain) :
    ∃ g, Slalom_d pairs w g w ∧ Guards_d M avoidTest w L U a g := by
  obtainₛ P,pow := ⟪𝒫(w)⟫
  obtainₛ g,fg,law := ⟪i ∈ w ↦ B ∈ P | values_sat_l(w,L,U,a,i,B)⟫ using pairs
  case total =>
    intro i _
    obtainₛ B,mem := ⟪y ∈ w | limitValue_sat_l[avoidTest] (w,L,U,a,i,y)⟫
    exact ⟨B,mem⟩
  case unique =>
    intro i _ B D test other
    exact Z.1.eq_of_same_members B D (fun y => (test y).trans (other y).symm)
  case bound =>
    intro i B _ test
    exact (pow B).mpr (fun y hy => ((test y).mp hy).1)
  refine ⟨g,⟨P,pow,fg,?_⟩,?_⟩
  · intro i B ib
    obtain ⟨hi,test⟩ := (law i B).mp ib
    exact slot_size Z hw filter ranked hi (fun y hy => ((test y).mp hy).2)
  intro i hi y hy x pair ok hit
  obtain_dep ⟨B,_,ib⟩ := fg.2.2 i hi
  exact (avoid_read Z w x g).mp ok i hi y B pair ib
    ((((law i B).mp ib).2 y).mpr ⟨hy,x,pair,hit⟩)

end Stem.Limit


end InfinitaryCombinatorics.CountableSupport

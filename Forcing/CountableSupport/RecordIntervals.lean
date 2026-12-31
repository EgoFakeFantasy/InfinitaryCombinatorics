import RecordSteps
import YesMetaZFC.SetTheory.Combinatorics.IntervalWindow
import Groupwise

/-! One request covers all splitting nodes and all thresholds of a tree. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace GroupwiseTrees
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Combinatorics
open Characteristics.Groupwise
variable {w A T B R S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}

/-- Choose internal endpoints so that a whole window starting
at any endpoint fits below the very next one. -/
theoremₛ endpoints (hw : M.IsOmega w) (fg : M.IsSetFunctionFromTo pairs g w w) :
    ∃ X, InfiniteReal_d M w X ∧
      ∀ a b y, M.mem a X → M.mem b X → M.mem a b → Entry_d M a y g → M.mem y b := by
  obtain_dep ⟨f,seq⟩ := ev_boundaries_l pairs Z hw fg
  have fn : M.IsSetFunctionFromTo pairs f w w := seq.1
  obtainₛ X,ran := ⟪ranₛ(f)⟫
  have sub : M.MemberSubset X w := fun x hx =>
    ((ran x).mp hx).elim fun _ e => fn.output_mem_of_pairMember e
  have o := hw.isOrdinal kp
  refine ⟨X,⟨sub,fun n hn => ?_⟩,?_⟩
  · obtain_dep ⟨i,si,hi⟩ := hw.1.2 n hn
    obtain_dep ⟨x,hx,ix⟩ := fn.2.2 i hi
    exact ⟨x,(ran x).mpr ⟨i,ix⟩,ev_lt_ord_le_l (o.mem hx) si.predecessor_mem
      (ev_boundaries_cofinal_l pairs zf hw seq i x ix)⟩
  intro a b y ha hb ab ay
  obtain_dep ⟨i,ia⟩ := (ran a).mp ha
  obtain_dep ⟨k,kb⟩ := (ran b).mp hb
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i (fn.input_mem_of_pairMember ia)
  obtain_dep ⟨x,_,jx⟩ := fn.2.2 j hj
  have yx := seq.2.2.2 i j a x sj ia jx a y (.inr rfl) ay
  rcases o.compare_eq_l Z.1 hj (fn.input_mem_of_pairMember kb) with e | jk | kj
  · subst j
    exact fn.1.2 k x b jx kb ▸ yx
  · exact (o.mem (sub b hb)).transitive x (seq.2.1 j k x b jk jx kb) y yx
  rcases (sj k).mp kj with ki | eq
  · exact (KP.mem_irrefl_d kp b
      ((o.mem (sub b hb)).transitive a ab b (seq.2.1 k i b a ki kb ia))).elim
  have same := Z.1.eq_of_same_members k i eq
  subst k
  exact (KP.mem_irrefl_d kp b (fn.1.2 i a b ia kb ▸ ab)).elim

/-- The section need only answer partition requests. Neither
openness nor the rest of the final family is needed at this stage. -/
def Answers (M : Structure.{u}) (w L : M.Domain) : Prop :=
  ∀ X, InfiniteReal_d M w X → ∃ Y, M.mem Y L ∧ ContainsBlocks_d M w X Y

/-- One answer Y works at every splitting node of p. -/
theoremₛ select (hw : M.IsOmega w) (pos : Pruning pairs w A T B R S)
    (hp : M.mem p A) (hit : Answers M w L) :
    ∃ Y, M.mem Y L ∧ ∀ s, M.mem s p → Miller.Split_d pairs w p s →
      ∀ n, M.mem n w → ∃ a b, M.mem n a ∧ Step_d pairs w p s a b ∧
        ∀ t, M.mem t b → ¬ M.mem t a → M.mem t Y := by
  obtain_dep ⟨g,fg,bounds⟩ := costs Z hw pos hp
  obtain_dep ⟨X,inf,fit⟩ := endpoints Z hw fg
  obtain_dep ⟨Y,hy,blocks⟩ := hit X inf
  refine ⟨Y,hy,fun s hs split n hn => ?_⟩
  obtain_dep ⟨k,hk,late⟩ := bounds s hs split
  obtain_dep ⟨l,hl,kl,nl⟩ := above_two Z hw hk hn
  obtain_dep ⟨a,ha,b,hb,la,ab,into⟩ := blocks l hl
  obtain_dep ⟨y,_,ay⟩ := fg.2.2 a (inf.1 a ha)
  have oa := (hw.isOrdinal kp).mem (inf.1 a ha)
  have yb := fit a b y ha hb ab ay
  refine ⟨a,y,oa.transitive l la n nl,late a y (oa.transitive l la k kl) ay,?_⟩
  exact fun t ty => into t (((hw.isOrdinal kp).mem (inf.1 b hb)).transitive y yb t ty)

end GroupwiseTrees
end InfinitaryCombinatorics.CountableSupport

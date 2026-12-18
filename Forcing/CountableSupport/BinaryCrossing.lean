import BinaryCandidates

/-! Charging each coordinate to its first covering stage. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

open Miller
variable {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

variable {X H J N L K : M.Domain}

variable {D V W Y E C G d l f h z w c o Z₀ P F U g : M.Domain}

/-- At the first stage whose threshold exceeds i, the *preceding*
threshold is at most i, so the front is affordable. The argument does
not require monotonicity of the thresholds. -/
theoremₛ crossing (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x o)
    (width : Narrow.Budget_d pairs ω h) (fn : M.IsSetFunctionFromTo pairs F ω ω)
    (law : ∀ n d, Entry_d M n d F → Threshold_d pairs ω B h n d)
    (run : Run pairs ω B A T o A J z) (sch : Schedule pairs ω B A H F J)
    (meet : Intersection M S J q) (od : Entry_d M o d F) (late : ¬ M.mem i d)
    (ik : Entry_d M i k h) : ∃ m v l, M.mem m ω ∧ M.MemberSubset q v ∧
      Responds_d pairs ω A H v m l ∧ M.mem i l ∧
      ∀ L, Level_d pairs v m L → M.CardinalLessOrEqual pairs L k := by
  obtainₛ C,cut := ⟪j ∈ ω | ∃ m v l, frame_sat_l(J,j,m,v) ∧ entry_sat_l(m,l,F) ∧ i ∈ l⟫
  have some : ∃ j, M.mem j C := by
    obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i (width.1.1.input_mem_of_pairMember ik)
    obtain_dep ⟨m,v,jv⟩ := run.total j hj
    obtain_dep ⟨l,_,ml⟩ := fn.2.2 m (run.valid j m v jv).2.1
    exact ⟨j,(cut j).mpr ⟨hj,m,v,l,jv,ml,
      (law m l ml).1 i (growing Z hw run j hj m v jv i ij.predecessor_mem)⟩⟩
  obtain_dep ⟨j,hc,least⟩ := KP.mem_minimal_exists_d kp some
  obtain_dep ⟨hj,m,v,l,jv,ml,il⟩ := (cut j).mp hc
  have nz : ∃ x, M.mem x j := by
    apply Classical.byContradiction
    intro no
    have eq := Z.1.eq_of_same_members j o fun x =>
      ⟨fun h => (no ⟨x,h⟩).elim,fun h => (empty x h).elim⟩
    subst j
    have mo := (run.unique o m v o z jv (run.first o empty)).1
    subst m
    exact late (fn.1.2 o l d ml od ▸ il)
  obtain_dep ⟨c,hwc,cj⟩ := hw.exists_predecessor_of_mem_of_nonempty zf hj nz
  obtain_dep ⟨n,u,cu⟩ := run.total c hwc
  obtain_dep ⟨a,_,na⟩ := fn.2.2 n (run.valid c n u cu).2.1
  have before : ¬ M.mem i a := fun ia => least c
    ((cut c).mpr ⟨hwc,n,u,a,cu,na,ia⟩) cj.predecessor_mem
  obtain_dep ⟨front,t,mt,response⟩ := sch c j n u m v cj cu jv
  have vu := (run.chain c j n u m v cj.predecessor_mem cu jv).2.1
  refine ⟨m,v,t,(run.valid j m v jv).2.1,below_all meet jv,response,fn.1.2 m l t ml mt ▸ il,?_⟩
  intro L level
  exact affordable Z hw width front.2 (law n a na) ik before
    (fun x hx => ⟨vu x (level x hx).1,(level x hx).2⟩)

end BinaryTree
end InfinitaryCombinatorics.CountableSupport

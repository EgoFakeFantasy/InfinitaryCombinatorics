import TowerBounds
import TowerEndpoints

/-! A failure of the tower equality forces a persistent interpolation gap.
Compare Ulrich, §§2–4, https://arxiv.org/abs/1810.09426. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w
local_alias "sub" => M.MemberSubset

theoremₛ image_almost (hw : M.IsOmega w) (fn : func g t w) (ran : M.IsRangeOf pairs X g)
    (hits : along t (fun n => ∃ x, ent n x g ∧ M.mem x A)) : fe X A := by
  obtain_dep ⟨E,ef,h⟩ := hits
  obtainₛ U,cut := ⟪n ∈ E | n ∈ t⟫
  obtainₛ f,r := ⟪g ↾ U⟫ using pairs
  have ff := r.isSetFunctionFromTo fn (fun n hn => ((cut n).mp hn).2)
  obtainₛ Y,ry := ⟪ranₛ(f)⟫ via ff
  have fu := ZF.finite_subset_l pairs zf ef (show sub U E from fun n hn => ((cut n).mp hn).1)
  refine ⟨Y,finite_range Z hw fu ⟨ff.1,ff.2.1⟩ ry,?_⟩
  intro x hx
  obtain_dep ⟨n,nx⟩ := (ran x).mp hx
  have hn := fn.input_mem_of_pairMember nx
  by_cases ne : M.mem n E
  · exact .inr ((ry x).mpr ⟨n,(r.2 n x).mpr ⟨(cut n).mpr ⟨ne,hn⟩,nx⟩⟩)
  obtain_dep ⟨y,ny,ya⟩ := h n hn ne
  exact .inl (fn.1.2 n y x ny nx ▸ ya)

/-- Evaluating one column already suffices, even on a further infinite
refinement. The values are unbounded in the model's own ω. -/
theoremₛ pseudo (hw : M.IsOmega w) (ht : inf t) (fn : func g t w)
    (ne : ∃ A, M.mem A S)
    (all : ∀ A, M.mem A S → ∀ m, M.mem m w →
      along t (fun n => ∃ x, ent n x g ∧ M.mem x A ∧ M.mem m x)) :
    ∃ X, Sp_pseudo_d pairs w S X := by
  obtainₛ X,ran := ⟪ranₛ(g)⟫
  have xw : sub X w := fun x hx => ((ran x).mp hx).elim fun _ e => fn.output_mem_of_pairMember e
  refine ⟨X,⟨xw,(infinite_iff Z hw xw).mpr ?_⟩,?_⟩
  · intro m hm
    obtain_dep ⟨A,ha⟩ := ne
    obtain_dep ⟨n,_,x,nx,_,mx⟩ := Along.live Z ht (all A ha m hm)
    exact ⟨x,(ran x).mpr ⟨n,nx⟩,mx⟩
  intro A ha
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  apply image_almost Z hw fn ran
  apply Along.mono Z (all A ha o ho)
  rintro _ ⟨x,nx,xa,_⟩
  exact ⟨x,nx,xa⟩

/-- The reduction. If no tower of size at most 𝔭 exists, there must
be a gap in a product of finite orders which survives every infinite
refinement. The right side is indexed by p, with no monotonicity
assumption before passing to a further support. -/
theoremₛ gap (hw : M.IsOmega w) (pn : PAt_d pairs w p) (closed : Closed pairs w p) :
    ∃ A H s R, Markers pairs w p A H ∧ inf s ∧ Paths M H R ∧ Cross pairs w s p A R ∧
      ¬ Interpolates pairs w s p A R := by
  obtain_dep ⟨S,size,bad⟩ := pn.2.1
  obtain_dep ⟨B,ok,ask⟩ := requests Z hw pn size bad
  obtain_dep ⟨A,H,mark⟩ := markers Z hw pn.1.1 closed
  obtain_dep ⟨s,v,hs,fill⟩ := Tables.fill Z hw pn closed mark ok
  obtain_dep ⟨R,paths,cross,read⟩ := Tables.endpoints Z hw hs mark fill
  refine ⟨A,H,s,R,mark,hs,paths,cross,?_⟩
  intro hit
  obtain_dep ⟨t,g,ht,fn,all⟩ := Tables.evaluate Z hw mark fill read hit
  have ne : ∃ A, M.mem A S := Classical.byContradiction fun no =>
    bad.2.2 ⟨w,omega_live Z hw,fun A ha => (no ⟨A,ha⟩).elim⟩
  apply bad.2.2
  apply pseudo Z hw ht fn ne
  intro Y hy m hm
  obtain_dep ⟨i,hi,need⟩ := ask Y hy m hm
  apply Along.mono Z (all i hi)
  rintro n ⟨x,nx,r⟩
  exact ⟨x,nx,need x r⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport

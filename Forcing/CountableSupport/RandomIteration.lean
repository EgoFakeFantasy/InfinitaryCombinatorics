import BinaryIterations

/-! Random forcing in the binary tree presentation. A tree has
positive fair-coin measure when some positive finite k works at every
level n, with 2^n ≤ k · |T ∩ 2^n|. All sizes below are interpreted
by injections in the current model. Trees can have dead ends. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Random
open BinaryTree YesMetaZFC.SetTheory.Descriptive

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Level_d / level_m (p n L) in M using I :=
  ⟪∀ x, x ∈ L ↔ x ∈ p ∧ Formula.satisfies_isSequenceOfLength_iff(x,n)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Positive_d / positive_m (ω S p) in M using I :=
  ⟪∃ k ∈ ω, (∃ u, u ∈ k) ∧ ∀ n ∈ ω, ∃ L K D,
    Level_d(S,n,L) ∧ Level_d(p,n,K) ∧ Formula.satisfies_isCartesianProduct_iff(D,k,K) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(L,D)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Condition_d / condition_m (ω S p) in M using I :=
  ⟪(∃ B, two_sat_l(B) ∧ fseq_space_sat_l(ω,B,S)) ∧ tree_sat_l(S,p) ∧ Positive_d(ω,S,p)⟫

theoremₛ level (p n : M.Domain) : ∃ L, Level_d pairs p n L := by
  obtainₛ L, h := ⟪x ∈ p | Formula.satisfies_isSequenceOfLength_iff(x,n)⟫ using pairs
  exact ⟨L,h⟩

variable {ω S p q : M.Domain}

theoremₛ positive_full (hw : M.IsOmega ω) (S : M.Domain) : Positive_d pairs ω S S := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨k,sk,hk⟩ := hw.1.2 o ho
  have ok := sk.predecessor_mem
  refine ⟨k,hk,⟨o,ok⟩,?_⟩
  intro n _
  obtain_dep ⟨L,hl⟩ := level Z S n
  obtainₛ D, prod := ⟪k × L⟫ using pairs
  obtainₛ f, fn, read := ⟪x ∈ L ↦ v ∈ D | kpair_sat_l(v,o,x)⟫ using pairs
  case total => exact fun x _ => (pairs).total o x
  case unique => exact fun _ _ _ _ => kpair_unique_l M Z.1
  case bound => exact fun x v hx hv => (prod v).mpr ⟨o,ok,x,hx,hv⟩
  refine ⟨L,L,D,hl,hl,prod,f,fn,?_⟩
  intro x y v a b
  exact (kpair_injective_l M ((read x v).mp a).2 ((read y v).mp b).2).2

theoremₛ positive_mono (h : Positive_d pairs ω S p) (sub : M.MemberSubset p q) :
    Positive_d pairs ω S q := by
  obtain_dep ⟨k,hk,ne,all⟩ := h
  refine ⟨k,hk,ne,?_⟩
  intro n hn
  obtain_dep ⟨L,K,D,hl,hk',prod,f,hf⟩ := all n hn
  obtain_dep ⟨J,hj⟩ := level Z q n
  obtainₛ E, prod' := ⟪k × J⟫ using pairs
  have de : M.MemberSubset D E := by
    intro v hv
    obtain_dep ⟨i,hi,x,hx,code⟩ := (prod v).mp hv
    obtain ⟨xp,xn⟩ := (hk' x).mp hx
    exact (prod' v).mpr ⟨i,hi,x,(hj x).mpr ⟨sub x xp,xn⟩,code⟩
  obtain_dep ⟨g,hg⟩ := ZF.exists_inclusionInjection zf pairs de
  exact ⟨L,J,E,hl,hj,prod',ZF.exists_compositionInjection zf pairs hf hg⟩

noncomputable def test : BinarySchema 1 :=
  { code := closedₛ condition_m (.bound 2) (.bound 1) .newest }

theoremₛ read (ω S p : M.Domain) : TreeFactor.Accept (M := M) test ω S p ↔
    Condition_d pairs ω S p := by
  unfold TreeFactor.Accept test
  exact readₛ condition_sat_l pairs Z.1
    (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env M 1).push S).push p)
    (.bound 2) (.bound 1) .newest

theoremₛ full : TreeFactor.Full.{u} test := by
  intro N nz ω hw
  obtain_dep ⟨S,⟨B,⟨two,space,tree,_⟩,_⟩,_⟩ := BinaryTree.full nz hw
  refine ⟨S,(read nz _ _ _).mpr ⟨⟨B,two,space⟩,tree,positive_full nz hw S⟩,?_⟩
  intro T h
  obtain_dep ⟨⟨C,two',space'⟩,_⟩ := (read nz _ _ _).mp h
  exact unique_space nz two two' space space'

noncomputable def formula := TreeFactor.formula test

theoremₛ ordered : Definable.Ordered.{u} formula := TreeFactor.ordered _ full

/-- The intersection tree is a common refinement precisely when
the two conditions are compatible. -/
theoremₛ compatible {A T r}
    (pos : TreeFactor.TreeOrder_d (M := M) test ω A T S) (hp : M.mem p A) (hq : M.mem q A)
    (meet : ∀ x, M.mem x r ↔ M.mem x p ∧ M.mem x q) :
    Cmp_d M A T A p q ↔ Positive_d pairs ω S r := by
  obtain_dep ⟨_,mem,_,edge⟩ := pos
  constructor
  · rintro ⟨v,⟨hv,_,vp⟩,vq⟩
    have posv := ((read Z ω S v).mp ((mem v).mp hv).2).2.2
    exact positive_mono Z posv (fun x hx => (meet x).mpr
      ⟨((edge v p).mp vp).2.2 x hx,((edge v q).mp vq).2.2 x hx⟩)
  intro hr
  obtain ⟨space,tp,_⟩ := (read Z ω S p).mp ((mem p).mp hp).2
  have tq := ((read Z ω S q).mp ((mem q).mp hq).2).2.1
  have rp : M.MemberSubset r p := fun x hx => ((meet x).mp hx).1
  have rq : M.MemberSubset r q := fun x hx => ((meet x).mp hx).2
  have rs : M.MemberSubset r S := fun x hx => tp.1 x (rp x hx)
  have ha : M.mem r A := by
    refine (mem r).mpr ⟨rs,(read Z ω S r).mpr ⟨space,⟨rs,?_⟩,hr⟩⟩
    intro x hx y hy yx
    exact (meet y).mpr ⟨tp.2 x (rp x hx) y hy yx,tq.2 x (rq x hx) y hy yx⟩
  exact ⟨r,⟨ha,fun e => KP.mem_irrefl_d kp A (e ▸ ha),(edge r p).mpr ⟨ha,hp,rp⟩⟩,
    (edge r q).mpr ⟨ha,hq,rq⟩⟩

end Random
end InfinitaryCombinatorics.CountableSupport

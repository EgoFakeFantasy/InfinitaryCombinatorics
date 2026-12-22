import Formalizations.UniversalNull.QuotientPanel
import YesMetaZFC.Model.SetTheory.Multiverse.UltrafilterExtension

/-! A rational r/s lies in the cell k of the mesh 1/n exactly
when k is the greatest integer at most n*r/s. Products are compared
as internally finite cardinals, including at nonstandard mesh sizes. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {o d e N O : M.Domain}
open CantorMass

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate AtLeast_d / atLeast_m (n k D X) in M using K₀ :=
  ⟪∃ C E, Formula.satisfies_isCartesianProduct_iff(C,k,D) ∧
    Formula.satisfies_isCartesianProduct_iff(E,n,X) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(C,E)⟫

set_predicate Cell_d / cell_m (n k D X) in M using K₀ :=
  ⟪(k ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(k,n)) ∧ AtLeast_d(n,k,D,X) ∧
    ∀ l, (l ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(l,n)) → AtLeast_d(n,l,D,X) →
      l ∈ k ∨ Formula.satisfies_extensionalEq_iff_eq(l,k)⟫

set_predicate CountCell_d / countCell_m (F x n k D) in M using K₀ :=
  ⟪∃ X, (∀ j, j ∈ X ↔ j ∈ D ∧ vote_sat_l(F,x,j)) ∧ Cell_d(n,k,D,X)⟫

set_predicate Usual_d / usual_m (H F x n k) in M using K₀ :=
  ⟪∃ W ∈ H, ∀ D ∈ W, CountCell_d(F,x,n,k,D)⟫
end

theoremₛ cell_exists (hw : M.IsOmega w) (hn : M.mem n w)
    (suc : M.SuccessorOf s n) (hs : M.mem s w) (D X : M.Domain) :
    ∃ k, M.mem k s ∧ Cell_d pairs n k D X := by
  obtainₛ B,cut := ⟪k ∈ s | atLeast_sat_l(n,k,D,X)⟫ using pairs
  have wo := hw.isOrdinal kp
  have sub : M.MemberSubset B s := fun k h => ((cut k).mp h).1
  have has : ∃ k, M.mem k B := by
    obtain_dep ⟨o,empty,ho⟩ := hw.1.1
    have os : M.mem o s := by
      rcases wo.compare_eq_l Z.1 ho hn with rfl | lt | gt
      · exact suc.predecessor_mem
      · exact (suc o).mpr (.inl lt)
      exact (empty n gt).elim
    obtainₛ C,cd := ⟪o × D⟫ using pairs
    obtainₛ E,ex := ⟪n × X⟫ using pairs
    refine ⟨o,(cut o).mpr ⟨os,C,E,cd,ex,CantorMass.inc Z ?_⟩⟩
    intro c hc
    obtain_dep ⟨a,ha,_⟩ := (cd c).mp hc
    exact (empty a ha).elim
  obtain_dep ⟨k,hk,high⟩ := ZF.finite_max_l pairs zf hw (wo.mem hs)
    ⟨s,hs,CantorMass.inc Z sub⟩ sub has
  refine ⟨k,sub k hk,((suc k).mp (sub k hk)).imp_right (Z.1.eq_of_same_members k n),
    ((cut k).mp hk).2,?_⟩
  intro l hl le
  apply high l
  refine (cut l).mpr ⟨(suc l).mpr ?_,le⟩
  rcases hl with lt | rfl
  · exact .inl lt
  exact .inr fun _ => Iff.rfl

theoremₛ usual_exists (hw : M.IsOmega w) (hn : M.mem n w)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (F x : M.Domain) :
    ∃ k, M.mem k w ∧ Usual_d pairs H F x n k := by
  obtain_dep ⟨s,suc,hs⟩ := hw.1.2 n hn
  apply Classical.byContradiction
  intro bad
  obtainₛ P,pow := ⟪𝒫(I)⟫
  obtainₛ f,fn,read := ⟪k ∈ s ↦ W ∈ H |
    ∀ D, D ∈ W ↔ D ∈ I ∧ ¬ countCell_sat_l(F,x,n,k,D)⟫ using pairs
  case total =>
    intro k _
    obtainₛ W,cut := ⟪D ∈ I | ¬ countCell_sat_l(F,x,n,k,D)⟫ using pairs
    exact ⟨W,cut⟩
  case unique => exact fun _ _ W Y a b => Z.1.eq_of_same_members _ _ fun D => (a D).trans (b D).symm
  case bound =>
    intro k W hk cut
    obtainₛ B,cell := ⟪D ∈ I | countCell_sat_l(F,x,n,k,D)⟫ using pairs
    have bi : M.MemberSubset B I := fun D h => ((cell D).mp h).1
    have comp D : M.mem D W ↔ M.mem D I ∧ ¬ M.mem D B := by
      rw [cut D,cell D]
      exact ⟨fun h => ⟨h.1,fun c => h.2 c.2⟩,fun h => ⟨h.1,fun c => h.2 ⟨h.1,c⟩⟩⟩
    exact (FilterZF.maximal_decides_d kp pow ultra bi comp).resolve_left fun bh =>
      bad ⟨k,(hw.isOrdinal kp).transitive s hs k hk,B,bh,fun D h => ((cell D).mp h).2⟩
  obtainₛ Y,ran := ⟪ranₛ(f)⟫
  have fy : M.IsSetFunctionFromTo pairs f s Y := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro k hk
    obtain_dep ⟨W,_,kw⟩ := fn.2.2 k hk
    exact ⟨W,(ran W).mpr ⟨k,kw⟩,kw⟩
  have small := ZF.finite_image_l pairs zf hw ⟨s,hs,CantorMass.refl Z s⟩ fy (by
    intro W h
    obtain_dep ⟨k,kw⟩ := (ran W).mp h
    exact ⟨k,fn.input_mem_of_pairMember kw,kw⟩)
  have sub W (h : M.mem W Y) := ((ran W).mp h).elim fun _ e => fn.output_mem_of_pairMember e
  obtain_dep ⟨K,meet⟩ := FilterZF.fi_meet_l zf I Y
  have kh := FilterZF.fi_filter_finite_meet_l pairs zf hw ultra.1 small sub meet
  obtain_dep ⟨D,dk⟩ := ultra.2.1 K kh
  obtainₛ X,cut := ⟪j ∈ D | vote_sat_l(F,x,j)⟫
  obtain_dep ⟨k,hk,cell⟩ := cell_exists Z hw hn suc hs D X
  obtain_dep ⟨W,wy,kw⟩ := fy.2.2 k hk
  exact (((((read k W).mp kw).2 D).mp (((meet D).mp dk).2 W wy)).2 ⟨X,cut,cell⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

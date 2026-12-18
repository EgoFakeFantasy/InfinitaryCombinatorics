import LocalBlocks
import PointwiseBounds

/-! Internal widths for the Laver property. Neither the rate of growth nor the size of the first block is assumed standard. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Positive_d / positive_m (w h) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧ ∀ i k, entry_sat_l(i,k,h) → ∃ z, z ∈ k⟫

set_predicate Budget_d / budget_m (w h) in M using I :=
  ⟪Positive_d(w,h) ∧ ∀ m ∈ w, ∃ t ∈ w, ∀ i ∈ w, i ∉ t →
    ∃ b ∈ w, entry_sat_l(i,b,h) ∧ m ∈ b⟫

set_predicate Square_d / square_m (k r) in M using I :=
  ⟪∃ P, Formula.satisfies_isCartesianProduct_iff(P,k,k) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(P,r)⟫

private set_predicate Need_d / need_m (j d) in M using I :=
  ⟪∃ k, Formula.satisfies_isSuccessor_iff(k,j) ∧ Square_d(k,d)⟫
end

def Room (I : kpair_convention_l.Interpretation M) (u h : M.Domain) : Prop :=
  ∀ i k r, Entry_d M i k u → Entry_d M i r h → Square_d I k r

private theoremₛ amounts (hw : M.IsOmega w) :
    ∃ A, M.IsSetFunctionFromTo pairs A w w ∧ ∀ j d, Entry_d M j d A → Need_d pairs j d := by
  let ρ := Definable.nilEnv w
  let φ : BinarySchema 0 := { code := closedₛ need_m (.bound 1) .newest }
  have rel j d : φ.denote ρ j d ↔ Need_d pairs j d :=
    readₛ need_sat_l pairs Z.1 ((ρ.push j).push d) (.bound 1) .newest
  obtain_dep ⟨A,f,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro j hj
    obtain_dep ⟨k,sk,hk⟩ := hw.1.2 j hj
    obtainₛ P, prod := ⟪k × k⟫ using pairs
    have fin : Finite_d pairs w k := ⟨k,hk,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
    obtain_dep ⟨d,hd,cap⟩ := ZF.finite_product_l pairs zf hw fin fin prod
    exact ⟨d,hd,(rel j d).mpr ⟨k,sk,P,prod,cap⟩⟩)
  exact ⟨A,f,fun j d jd => (rel j d).mp (law j d jd)⟩

private theoremₛ first_square (sk : M.SuccessorOf k j) (empty : ∀ x, ¬ M.mem x j)
    (pos : ∃ x, M.mem x r) : Square_d pairs k r := by
  obtainₛ P,prod := ⟪k × k⟫ using pairs
  obtain_dep ⟨x,hx⟩ := pos
  obtain_dep ⟨f,fn,_⟩ := ZF.exists_constantFunction zf pairs (source := P) hx
  have single (a) (ha : M.mem a k) : a = j := by
    rcases (sk a).mp ha with aj | eq
    · exact (empty a aj).elim
    exact Z.1.eq_of_same_members _ _ eq
  refine ⟨P,prod,f,fn,?_⟩
  intro a b c ac bc
  obtain_dep ⟨d,hd,e,he,de⟩ := (prod a).mp (fn.input_mem_of_pairMember ac)
  obtain_dep ⟨v,hv,t,ht,vt⟩ := (prod b).mp (fn.input_mem_of_pairMember bc)
  exact kpair_unique_l M Z.1 de ((single v hv).trans (single d hd).symm ▸
    (single t ht).trans (single e he).symm ▸ vt)

/-- Slow the given budget down until the product of two new rows
fits at every index, including the initial (possibly long) block. -/
theoremₛ split_budget (hw : M.IsOmega w) (budget : Budget_d pairs w h) :
    ∃ u, Budget_d pairs w u ∧ Room pairs u h := by
  obtain_dep ⟨A,fn,need⟩ := amounts Z hw
  obtain_dep ⟨L,J,bl⟩ := WidthCoding.blocks Z hw budget.1.1 fn budget.2
  obtainₛ u,fu,read := ⟪i ∈ w ↦ k ∈ w | ∃ j, entry_sat_l(i,j,J) ∧
    Formula.satisfies_isSuccessor_iff(k,j)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨j,hj,ij⟩ := bl.index.2.2 i hi
    obtain_dep ⟨k,sk,_⟩ := hw.1.2 j hj
    exact ⟨k,j,ij,sk⟩
  case unique =>
    rintro i _ k t ⟨j,ij,sk⟩ ⟨l,il,st⟩
    exact sk.eq Z.1 (bl.index.1.2 i l j il ij ▸ st)
  case bound =>
    rintro i k _ ⟨j,ij,sk⟩
    obtain_dep ⟨m,sm,hm⟩ := hw.1.2 j (bl.index.output_mem_of_pairMember ij)
    exact sm.eq Z.1 sk ▸ hm
  refine ⟨u,⟨⟨fu,?_⟩,?_⟩,?_⟩
  · intro i k ik
    obtain_dep ⟨j,_,sk⟩ := ((read i k).mp ik).2
    exact ⟨j,sk.predecessor_mem⟩
  · intro t ht
    obtain_dep ⟨n,hn,late⟩ := bl.later t ht
    refine ⟨n,hn,fun i hi ni => ?_⟩
    obtain_dep ⟨k,hk,ik⟩ := fu.2.2 i hi
    obtain_dep ⟨j,ij,sk⟩ := ((read i k).mp ik).2
    exact ⟨k,hk,ik,(sk t).mpr (.inl (late i j ij ni))⟩
  intro i k r ik ir
  obtain_dep ⟨j,ij,sk⟩ := ((read i k).mp ik).2
  by_cases nonempty : ∃ v, M.mem v j
  · obtain_dep ⟨d,_,jd⟩ := fn.2.2 j (bl.index.output_mem_of_pairMember ij)
    obtain_dep ⟨l,sl,P,prod,f,inj⟩ := need j d jd
    have eq := sl.eq Z.1 sk
    subst l
    have sub := ((hw.isOrdinal kp).mem (budget.1.1.output_mem_of_pairMember ir)).transitive.memberSubset
      (bl.room i j r d ij nonempty ir jd)
    obtain_dep ⟨g,inc⟩ := ZF.exists_inclusionInjection zf pairs sub
    exact ⟨P,prod,ZF.exists_compositionInjection zf pairs inj inc⟩
  obtain_dep ⟨o,ho⟩ := budget.1.2 i r ir
  exact first_square Z sk (fun v hv => nonempty ⟨v,hv⟩) ⟨o,ho⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport

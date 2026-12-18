import CantorSeries
import YesMetaZFC.SetTheory.Combinatorics.Splitting

/-! Countable unions of fair-coin null sets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

open YesMetaZFC.SetTheory.Combinatorics

theoremₛ tail_index (hw : M.IsOmega w) (hk : M.mem k w) (count : card I w) :
    ∃ J, M.IsSetInjectionFromTo pairs J I w ∧ ∀ X i, ent X i J → ¬ M.mem i k := by
  obtainₛ T,cut := ⟪i ∈ w | i ∉ k⟫
  have sub : M.MemberSubset T w := fun i h => ((cut i).mp h).1
  obtain_dep ⟨g,hg⟩ := sp_infinite_omega_l pairs zf hw sub (by
    intro ft
    obtain_dep ⟨m,hm,bound⟩ := ZF.finite_nat_bound_l pairs zf hw ft sub
    obtain_dep ⟨n,hn,kn,mn⟩ := join_nat Z hw hk hm
    have nn := KP.mem_irrefl_d kp n
    exact nn (mn n (bound n ((cut n).mpr ⟨hn,fun e => nn (kn n e)⟩))))
  obtain_dep ⟨J,hj⟩ := trans Z count ⟨g,hg.1⟩
  refine ⟨J,⟨⟨hj.1.1,hj.1.2.1,?_⟩,hj.2⟩,?_⟩
  · intro X hx
    obtain_dep ⟨i,hi,e⟩ := hj.1.2.2 X hx
    exact ⟨i,sub i hi,e⟩
  exact fun X i e => ((cut i).mp (hj.1.output_mem_of_pairMember e)).2

variable (L : kpair_convention_l.Interpretation M) in
set_predicate Reserve_d / reserve_m (w P J X U) in M using L :=
  ⟪open_sat_l(w,P,U) ∧ X ⊆ U ∧ ∀ i l, entry_sat_l(X,i,J) →
    Formula.satisfies_isSuccessor_iff(l,i) → light_sat_l(w,P,l,U)⟫

/-- A single internal choice of an open cover for each member of
a countable family. Its position in the tail fixes the budget. -/
theoremₛ reserve (hw : M.IsOmega w) (hk : M.mem k w) (count : card I w)
    (small : ∀ X, M.mem X I → Null_d pairs w P X) :
    ∃ F, Series pairs w P F ∧ ∀ X, M.mem X I → ∀ x, M.mem x X → Tail_d M w F k x := by
  obtain_dep ⟨J,inj,late⟩ := tail_index Z hw hk count
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  let ρ := (((Definable.nilEnv w).push w).push P).push J
  let φ : BinarySchema 3 := {
    code := closedₛ reserve_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X U : φ.denote ρ X U ↔ Reserve_d pairs w P J X U :=
    readₛ reserve_sat_l pairs Z.1 ((ρ.push X).push U)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := I) (Y := Q) (by
    intro X hx
    obtain_dep ⟨i,hi,xi⟩ := inj.1.2.2 X hx
    obtain_dep ⟨l,s,hl⟩ := hw.1.2 i hi
    obtain_dep ⟨U,op,cost,xu⟩ := (small X hx).2 l hl
    refine ⟨U,(pq U).mpr op.1,(rel X U).mpr ⟨op,xu,?_⟩⟩
    intro j m xj t
    have eq := inj.1.1.2 X i j xi xj
    subst j
    exact s.eq Z.1 t ▸ cost)
  obtainₛ W,un := ⟪w ∪ Q⟫
  obtainₛ F,graph,edge := ⟪i,U ∈ W | ∃ X, entry_sat_l(X,i,J) ∧ entry_sat_l(X,U,G)⟫ using pairs
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · intro i X Y _ ix iy
    obtain_dep ⟨_,_,A,ai,ax⟩ := (edge i X).mp ix
    obtain_dep ⟨_,_,B,bi,by'⟩ := (edge i Y).mp iy
    have eq := inj.2 A B i ai bi
    subst B
    exact fn.1.2 A X Y ax by'
  · intro i U _ iu
    obtain_dep ⟨_,_,X,_,xu⟩ := (edge i U).mp iu
    exact ((rel X U).mp (law X U xu)).1
  · intro i l U _ s _ iu
    obtain_dep ⟨_,_,X,xi,xu⟩ := (edge i U).mp iu
    exact ((rel X U).mp (law X U xu)).2.2 i l xi s
  intro X hx x h
  obtain_dep ⟨i,hi,xi⟩ := inj.1.2.2 X hx
  obtain_dep ⟨U,hu,xu⟩ := fn.2.2 X hx
  exact ⟨i,hi,late X i xi,U,(edge i U).mpr
    ⟨(un i).mpr (.inl hi),(un U).mpr (.inr hu),X,xi,xu⟩,((rel X U).mp (law X U xu)).2.1 x h⟩

theoremₛ countable_union (hw : M.IsOmega w) (power : pow P w)
    (count : card I w) (small : ∀ X, M.mem X I → Null_d pairs w P X)
    (cover : ∀ x, M.mem x Y → ∃ X, M.mem X I ∧ M.mem x X) :
    Null_d pairs w P Y := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain_dep ⟨X,hX,xX⟩ := cover x hx
    exact (small X hX).1 x xX
  intro k hk
  obtain_dep ⟨F,series,hit⟩ := reserve Z hw hk count small
  obtain_dep ⟨U,op,light,law⟩ := small_tail Z hw power series hk
  refine ⟨U,op,light,?_⟩
  intro x hx
  obtain_dep ⟨X,hX,xX⟩ := cover x hx
  exact (law x).mpr (hit X hX x xX)

end CantorMass
end InfinitaryCombinatorics.CountableSupport

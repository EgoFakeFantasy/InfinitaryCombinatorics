import CantorTail

/-! Countable geometric covers and the limsup null test. -/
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

/-- One open set per occupied position, of cost at most 2⁻⁽ⁱ⁺¹⁾.
Positions may be unused. -/
structure Series (J : kpair_convention_l.Interpretation M) (w P F : M.Domain) : Prop where
  unique : ∀ i X Y, M.mem i w → ent i X F → ent i Y F → X = Y
  op : ∀ i U, M.mem i w → ent i U F → Open_d M w P U
  pay : ∀ i l U, M.mem i w → M.SuccessorOf l i → M.mem l w → ent i U F → Light_d J w P l U

theoremₛ excess_lt (hw : M.IsOmega w) (hk : M.mem k w) (hb : M.mem b w)
    (bad : Excess_d pairs w P F b k) : M.mem k b := by
  obtain_dep ⟨C,_,big,cov⟩ := bad
  apply Classical.byContradiction
  intro no
  apply big
  apply tiny_empty Z hw
  intro x hx
  obtain_dep ⟨i,ib,ik,_⟩ := cov x hx
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 hk hb with rfl | lt | gt
  · exact ik ib
  · exact no lt
  exact ik (((hw.isOrdinal kp).mem hk).transitive b gt i ib)

/-- The geometric tail estimate. Compactness first bounds the rows.
A last counterexample among the bounded indices cannot exist because
deleting one clopen layer would yield a later counterexample. -/
theoremₛ geometric (hw : M.IsOmega w) (power : pow P w)
    (series : Series pairs w P F) (hk : M.mem k w) (cl : Clopen_d M w P C)
    (cov : ∀ x, M.mem x C → ∃ i, M.mem i w ∧ ¬ M.mem i k ∧ ∃ U, ent i U F ∧ M.mem x U) :
    Tiny_d pairs w k C := by
  obtain_dep ⟨b,hb,early⟩ := cut_tail Z hw power cl (k := k) (F := F) (by
    intro x hx
    obtain_dep ⟨i,hi,ik,U,iu,xu⟩ := cov x hx
    exact ⟨i,hi,ik,U,iu,series.op i U hi iu,xu⟩)
  apply Classical.byContradiction
  intro no
  have bad : Excess_d pairs w P F b k := ⟨C,cl,no,early⟩
  obtainₛ A,cut := ⟪i ∈ b | excess_sat_l(w,P,F,b,i)⟫ using pairs
  have ab : M.MemberSubset A b := fun x h => ((cut x).mp h).1
  obtain_dep ⟨i,hi,max⟩ := ZF.finite_max_l pairs zf hw ((hw.isOrdinal kp).mem hb)
    ⟨b,hb,inc Z ab⟩ ab ⟨k,(cut k).mpr ⟨excess_lt Z hw hk hb bad,bad⟩⟩
  have iw := (hw.isOrdinal kp).transitive b hb i (ab i hi)
  obtain_dep ⟨l,s,hl⟩ := hw.1.2 i iw
  have next := shift_excess Z hw hb s hl (fun X Y => series.unique i X Y iw)
    (fun U => series.pay i l U iw s hl) ((cut i).mp hi).2
  rcases max l ((cut l).mpr ⟨excess_lt Z hw hl hb next,next⟩) with li | eq
  · exact KP.mem_irrefl_d kp i (((hw.isOrdinal kp).mem iw).transitive l li i s.predecessor_mem)
  exact KP.mem_irrefl_d kp i (eq ▸ s.predecessor_mem)

variable (M : Structure.{u}) in
set_predicate Tail_d / tail_m (w F k x) in M :=
  ⟪∃ i ∈ w, i ∉ k ∧ ∃ U, entry_sat_l(i,U,F) ∧ x ∈ U⟫

theoremₛ small_tail (hw : M.IsOmega w) (power : pow P w)
    (series : Series pairs w P F) (hk : M.mem k w) :
    ∃ V, Open_d M w P V ∧ Light_d pairs w P k V ∧ ∀ x, M.mem x V ↔ Tail_d M w F k x := by
  obtainₛ V,cut := ⟪x ∈ P | tail_sat_l(w,F,k,x)⟫
  refine ⟨V,⟨fun x h => ((cut x).mp h).1,?_⟩,?_,?_⟩
  · intro x hx
    obtain_dep ⟨_,i,hi,ik,U,iu,xu⟩ := (cut x).mp hx
    obtain_dep ⟨m,hm,near⟩ := (series.op i U hi iu).2 x xu
    exact ⟨m,hm,fun y hy h => (cut y).mpr ⟨hy,i,hi,ik,U,iu,near y hy h⟩⟩
  · intro C cl sub
    exact geometric Z hw power series hk cl (fun x hx => ((cut x).mp (sub x hx)).2)
  intro x
  refine (cut x).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain_dep ⟨i,hi,_,U,iu,xu⟩ := h
  exact (series.op i U hi iu).1 x xu

/-- The first Borel–Cantelli estimate with a geometric majorant. -/
theoremₛ limsup_null (hw : M.IsOmega w) (power : pow P w)
    (series : Series pairs w P F) (sub : M.MemberSubset X P)
    (hits : ∀ x, M.mem x X → ∀ k, M.mem k w → Tail_d M w F k x) : Null_d pairs w P X := by
  refine ⟨sub,?_⟩
  intro k hk
  obtain_dep ⟨V,op,light,law⟩ := small_tail Z hw power series hk
  exact ⟨V,op,light,fun x hx => (law x).mpr (hits x hx k hk)⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport

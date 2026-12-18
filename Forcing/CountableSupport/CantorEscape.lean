import CantorNested

/-! Escaping a trap forces the limsup to meet the positive complement. -/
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

variable (M : Structure.{u}) in
set_predicate Refine_d / refine_m (w E f n C A) in M :=
  ⟪A ⊆ C ∧ ∀ x ∈ A, late_sat_l(w,E,f,n,x)⟫

/-- Missing the slalom arbitrarily late makes the chosen cells
dense below every positive clopen, relative to P outside U. -/
theoremₛ refine_rich (hw : M.IsOmega w) (power : pow P w) (g : Grid pairs w E)
    (dict : Book_d M w P B) (names : M.IsSetInjectionFromTo pairs F B w)
    (read : ∀ i, M.mem i w → ∀ j, M.mem j w → (ent i j s ↔ List_d pairs w P U E F i j))
    (miss : ¬ WidthCoding.Captures M w f s) (hn : M.mem n w)
    (cl : Clopen_d M w P C) (rich : Rich_d pairs w P U C) :
    ∃ A, Clopen_d M w P A ∧ Rich_d pairs w P U A ∧ Refine_d M w E f n C A := by
  obtain_dep ⟨a,ha,ca⟩ := names.1.2.2 C ((dict C).mpr cl)
  obtain_dep ⟨d,hd,heavy⟩ := rich
  obtain_dep ⟨m,hm,am,dm⟩ := join_nat Z hw ha hd
  obtain_dep ⟨t,ht,mt,nt⟩ := join_nat Z hw hm hn
  have escape : ∃ i, M.mem i w ∧ ¬ M.mem i t ∧ ∃ j, M.mem j w ∧ ent i j f ∧ ¬ ent i j s :=
    Classical.byContradiction fun no => miss ⟨t,ht,fun i hi it j hj ij =>
      Classical.byContradiction fun absent => no ⟨i,hi,it,j,hj,ij,absent⟩⟩
  obtain_dep ⟨i,hi,it,j,hj,ij,absent⟩ := escape
  obtain_dep ⟨k,succ,hk⟩ := hw.1.2 i hi
  have ins x (hx : M.mem x w) (xt : M.MemberSubset x t) : M.mem x k := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hx hi with eq | lt | gt
    · exact eq.symm ▸ succ.predecessor_mem
    · exact (succ x).mpr (.inl lt)
    exact (it (xt i gt)).elim
  have ak := ins a ha (fun y h => mt y (am y h))
  have dk := ins d hd (fun y h => mt y (dm y h))
  obtain_dep ⟨A,r⟩ := cell Z C E k j
  obtain_dep ⟨D,b⟩ := cell Z P E k j
  have cd := (cell_cost Z hw power g hk hj b).1
  refine ⟨A,clopen_inter Z hw cl cd ?_,?_,fun x h => ((r x).mp h).1,?_⟩
  · intro x
    refine (r x).trans ⟨fun h => ⟨h.1,(b x).mpr ⟨cl.1 x h.1,h.2⟩⟩,
      fun h => ⟨h.1,((b x).mp h.2).2⟩⟩
  · apply Classical.byContradiction
    intro thin
    exact absent ((read i hi j hj).mpr ⟨k,succ,a,ak,C,ca,⟨d,dk,heavy⟩,A,r,thin⟩)
  exact fun x h => ⟨i,hi,fun e => it (nt i e),j,k,ij,succ,((r x).mp h).2⟩

/-- A counterexample would give a point in the limsup outside the
chosen open cover. The entire descending sequence is internal. -/
theoremₛ captures (hw : M.IsOmega w) (power : pow P w) (g : Grid pairs w E)
    (dict : Book_d M w P B) (names : M.IsSetInjectionFromTo pairs F B w)
    (lim : Target_d M w P E f Y) (bound : Trap_d pairs w P E F X s)
    (sub : M.MemberSubset Y X) : WidthCoding.Captures M w f s := by
  apply Classical.byContradiction
  intro miss
  obtain_dep ⟨U,op,xu,rich,read⟩ := bound
  obtainₛ Q,cut := ⟪C ∈ B | rich_sat_l(w,P,U,C)⟫ using pairs
  have begin' := (cut P).mpr ⟨(dict P).mpr (full hw P),rich⟩
  let ρ := (((Definable.nilEnv w).push w).push E).push f
  let φ : UnarySchema (3+2) := {
    code := closedₛ refine_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n C A : φ.denote ((ρ.push n).push C) A ↔ Refine_d M w E f n C A :=
    readₛ refine_sat_l M Z.1 (((ρ.push n).push C).push A)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H,fn,_,step⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw begin' (by
    intro n C hn hc
    obtain ⟨cb,pos⟩ := (cut C).mp hc
    obtain_dep ⟨A,cl,heavy,h⟩ := refine_rich Z hw power g dict names read miss hn ((dict C).mp cb) pos
    exact ⟨A,(cut A).mpr ⟨(dict A).mpr cl,heavy⟩,(rel n C A).mpr h⟩)
  obtain_dep ⟨x,xp,out,all⟩ := nested_point Z hw power op fn (by
    intro i C ic
    obtain ⟨cb,pos⟩ := (cut C).mp (fn.output_mem_of_pairMember ic)
    exact ⟨(dict C).mp cb,pos⟩)
    (fun i j C A r ic ja => ((rel i C A).mp (step i j C A r ic ja)).1)
  apply out
  apply xu x
  apply sub x
  refine (lim x).mpr ⟨xp,?_⟩
  intro n hn
  obtain_dep ⟨m,r,hm⟩ := hw.1.2 n hn
  obtain_dep ⟨C,_,nc⟩ := fn.2.2 n hn
  obtain_dep ⟨A,_,ma⟩ := fn.2.2 m hm
  exact ((rel n C A).mp (step n m C A r nc ma)).2 x (all m A ma)

end CantorMass
end InfinitaryCombinatorics.CountableSupport

import Formalizations.UniversalNull.FullRandom
import CantorClosed

/-! Reading closed sets after adding a full random real. An old closed
set K stands for its tree of finite prefixes, not its old set of points.
We separate a condition from K at a single internal level, even when
that level is nonstandard from the outside. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B E F G H I J K L S U W Y z : M.Domain}


open YesMetaZFC.SetTheory.Internal
section
variable (M : Structure.{u})
set_predicate Apart_d / apart_m (w Y K) in M :=
  ⟪∃ n ∈ w, ∀ y ∈ Y, ∀ k ∈ K, ¬ CantorMass.agree_sat_l(n,y,k)⟫

set_predicate InTree_d / inTree_m (w K x) in M :=
  ⟪∀ n ∈ w, ∃ y ∈ K, CantorMass.agree_sat_l(n,x,y)⟫
end

theorem closed_complement {U : M.Domain} (closed : Closed_d M w P K)
    (diff : ∀ x, M.mem x U ↔ M.mem x P ∧ ¬ M.mem x K) : Open_d M w P U := by
  refine ⟨fun x h => ((diff x).mp h).1,?_⟩
  intro x h
  obtain ⟨xp,xk⟩ := (diff x).mp h
  obtain_dep ⟨n,hn,sep⟩ := closed.2 x xp xk
  exact ⟨n,hn,fun y hy a => (diff y).mpr ⟨hy,sep y hy a⟩⟩

variable (hw : M.IsOmega w) (random : Full_d pairs w P D V)
include hw random

/-- An open set meeting X in positive measure already does so on
a clopen subset. Otherwise the error on X is arbitrarily small. -/
theoremₛ clopen_part (hx : M.mem X D) (op : Open_d M w P U)
    (no : ∀ Y, M.mem Y D → M.MemberSubset Y X → ∀ C, Clopen_d M w P C →
      M.MemberSubset C U → M.MemberSubset Y C → False) :
    ∀ i, M.mem i w → ∃ W, Error_d pairs w P i W ∧
      ∀ x, M.mem x X → M.mem x U → M.mem x W := by
  intro i hi
  have py := random.2.1.1
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨C,H,cl,cu,err,cut⟩ := open_piece Z hw py op hj
  obtainₛ Y,meet := ⟪x ∈ X | x ∈ C⟫
  have my := measurable_inter Z hw py ((random.1 X).mp hx).1
    (meas_open Z hw py (open_of_clopen cl)) meet
  have ny : Null_d pairs w P Y := Classical.byContradiction fun big =>
    no Y ((random.1 Y).mpr ⟨my,big⟩) (fun x h => ((meet x).mp h).1) C cl cu
      (fun x h => ((meet x).mp h).2)
  obtain_dep ⟨O,oo,light,sub⟩ := ny.2 j hj
  obtain_dep ⟨W,ew,un⟩ := error_add Z hw py hj sj.predecessor_mem err ⟨oo,light⟩
  refine ⟨W,ew,fun x xx xu => (un x).mpr ?_⟩
  by_cases xc : M.mem x C
  · exact .inr (sub x ((meet x).mpr ⟨xx,xc⟩))
  exact .inl ((cut x).mpr ⟨xu,xc⟩)

theoremₛ decide_closed (closed : Closed_d M w P K) (hx : M.mem X D) :
    ∃ Y, M.mem Y D ∧ ent Y X V ∧ (M.MemberSubset Y K ∨ Apart_d M w Y K) := by
  have inc := random.2.1.2.2.2.1
  obtainₛ U,diff := ⟪x ∈ P | x ∉ K⟫
  have op := closed_complement closed diff
  have py := random.2.1.1
  obtain ⟨mx,big⟩ := (random.1 X).mp hx
  apply Classical.byContradiction
  intro none
  have small := clopen_part Z hw random hx op (by
    rintro Y hy yx C ⟨_,n,hn,dec⟩ cu yc
    refine none ⟨Y,hy,(inc Y hy X hx).mpr yx,.inr ⟨n,hn,?_⟩⟩
    intro y yy k hk a
    exact ((diff k).mp (cu k (dec y (yc y yy) k (closed.1 k hk) a))).2 hk)
  obtainₛ Y,meet := ⟪x ∈ X | x ∉ U⟫
  have my := meas_diff Z hw py mx (meas_open Z hw py op) meet
  have ny : Null_d pairs w P Y := by
    apply Classical.byContradiction
    intro pos
    have hy := (random.1 Y).mpr ⟨my,pos⟩
    refine none ⟨Y,hy,(inc Y hy X hx).mpr (fun x h => ((meet x).mp h).1),.inl ?_⟩
    intro x h
    apply Classical.byContradiction
    exact fun n => ((meet x).mp h).2 ((diff x).mpr ⟨my.1 x h,n⟩)
  apply big
  refine ⟨mx.1,?_⟩
  intro i hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨O,oo,light,sub⟩ := ny.2 j hj
  obtain_dep ⟨W,ew,part⟩ := small j hj
  obtain_dep ⟨B,eb,un⟩ := error_add Z hw py hj sj.predecessor_mem ew ⟨oo,light⟩
  refine ⟨B,eb.1,eb.2,fun x xx => (un x).mpr ?_⟩
  by_cases xu : M.mem x U
  · exact .inl (part x xx xu)
  exact .inr (sub x ((meet x).mpr ⟨xx,xu⟩))

theoremₛ generic_closed {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
    (closed : Closed_d M w P K) : Ω K ∨ ∃ Y, Ω Y ∧ Apart_d M w Y K := by
  obtainₛ L,cut := ⟪Y ∈ D | Y ⊆ K ∨ apart_sat_l(w,Y,K)⟫
  obtain_dep ⟨X,gx⟩ := gen.inhabited
  obtain_dep ⟨Y,gy,hy⟩ := gen.meets X gx L (by
    intro B step
    obtain_dep ⟨A,ha,ab,dec⟩ := decide_closed Z hw random closed step.1
    exact ⟨A,⟨ha,fun e => KP.mem_irrefl_d kp D (e ▸ ha),ab⟩,(cut A).mpr ⟨ha,dec⟩⟩)
  obtain ⟨yd,dec⟩ := (cut Y).mp hy
  rcases dec with sub | apart
  · obtainₛ U,diff := ⟪x ∈ P | x ∉ K⟫
    have op := closed_complement closed diff
    have py := random.2.1.1
    have mk : Meas_d pairs w P K := by
      apply meas_diff Z hw py (meas_open Z hw py (open_of_clopen (CantorMass.full hw P)))
        (meas_open Z hw py op)
      intro x
      exact ⟨fun h => ⟨closed.1 x h,fun hu => ((diff x).mp hu).2 h⟩,
        fun h => Classical.byContradiction fun n => h.2 ((diff x).mpr ⟨h.1,n⟩)⟩
    have hk := (random.1 K).mpr ⟨mk,fun nk => ((random.1 Y).mp yd).2 (null_sub Z nk sub)⟩
    exact .inl (gen.upward Y K gy hk ((random.2.1.2.2.2.1 Y yd K hk).mpr sub))
  exact .inr ⟨Y,gy,apart⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

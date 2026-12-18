import GuardedName

/-! Two colours in the generic filter of the last Laver forcing. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

open Laver in
include Z in
/-- A bounded alternative cannot occur in a filter seeing unboundedly
many marks. Use directedness here, since a chart need not be downward closed. -/
theoremₛ chart_colour (pos : TreeFactor.TreeOrder_d (M := M) test ω A T S)
    (gen : Generic_d M A T A U) (gq : U q) (test : Protect_d M ω A K X q)
    (hk : M.mem H K) (live : ∀ k, M.mem k ω → ∃ n, M.mem n ω ∧ M.mem k n ∧
      ∃ d, U d ∧ Entry_d M n d H) (hi : M.mem i ω) :
    ∃ n, M.mem n ω ∧ M.mem i n ∧ M.mem n X ∧ ∃ d, U d ∧ Entry_d M n d H := by
  obtainₛ D,cut := ⟪s ∈ A | Laver.answer_sat_l(ω,A,H,X,i,s)⟫
  have edge := pos.2.2.2
  obtain_dep ⟨s,gs,sd⟩ := gen.meets q gq D (by
    intro r hr
    obtain_dep ⟨s,hs,sr,ans⟩ := test H hk i hi r hr.1 ((edge r q).mp hr.2.2).2.2
    exact ⟨s,⟨hs,fun eq => KP.mem_irrefl_d kp A (eq ▸ hs),(edge s r).mpr ⟨hs,hr.1,sr⟩⟩,
      (cut s).mpr ⟨hs,ans⟩⟩)
  rcases ((cut s).mp sd).2 with ⟨k,hk',stop⟩ | ⟨n,hn,above,nx,d,hd,sub,hit⟩
  · obtain_dep ⟨n,hn,kn,d,gd,hit⟩ := live k hk'
    obtain_dep ⟨t,gt,ts,td⟩ := gen.directed s d gs gd
    exact (stop n hn kn t (gen.proper t gt).1 ((edge t s).mp ts).2.2
      ⟨d,(gen.proper d gd).1,((edge t d).mp td).2.2,hit⟩).elim
  exact ⟨n,hn,above,nx,d,gen.upward s d gs hd ((edge s d).mpr ⟨(gen.proper s gs).1,hd,sub⟩),hit⟩

include Z in
theoremₛ chart_answers (pos : TreeFactor.TreeOrder_d (M := M) Laver.test ω A T S)
    (gen : Generic_d M A T A U) (gq : U q) (test : AllCharts_d M ω A N X q)
    (hn : M.mem H N) (chart : Laver.Chart_d M ω A H)
    (live : ∀ k, M.mem k ω → ∃ n, M.mem n ω ∧ M.mem k n ∧ ∃ d, U d ∧ Entry_d M n d H)
    (hi : M.mem i ω) :
    (∃ n, M.mem n ω ∧ M.mem i n ∧ M.mem n X ∧ ∃ d, U d ∧ Entry_d M n d H) ∧
    (∃ n, M.mem n ω ∧ M.mem i n ∧ ¬ M.mem n X ∧ ∃ d, U d ∧ Entry_d M n d H) := by
  obtain_dep ⟨K,unit⟩ := KP.exists_singleton kp H
  obtain_dep ⟨Y,law,left,right⟩ := test K (by
    intro F hf
    have eq := (unit F).mp hf
    subst F
    exact ⟨hn,chart⟩)
  have hk := (unit H).mpr rfl
  obtain_dep ⟨n,h,ine,ny,hit⟩ := chart_colour Z pos gen gq right hk live hi
  exact ⟨chart_colour Z pos gen gq left hk live hi,n,h,ine,((law n).mp ny).2,hit⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport

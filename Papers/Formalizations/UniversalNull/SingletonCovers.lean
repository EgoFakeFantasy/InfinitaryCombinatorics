import Formalizations.UniversalNull.InternalFamilies

/-! Singletons are small for every probability. The compact
partition property used here is verified for all internal indices
in the quotient below. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "card" => M.CardinalLessOrEqual pairs

variable {w P C E D L A z o d t X Y F I G H N K B a b i j k W R : M.Domain}

def HasCells (M : Structure.{u}) (w P C : M.Domain) :=
  ∀ k, M.mem k w → ∀ x, M.mem x P →
    ∃ W, M.mem W C ∧ M.mem x W ∧ ThinCell_d M k W

include Z in
theoremₛ two_cells_join (empty : ∀ x, ¬ M.mem x E)
    (pr : Pair_d M R E W) : JoinClosed_d M C R := by
  intro U _ V _ T _ join left right
  apply (pr T).mpr
  rcases (pr U).mp left with rfl|rfl <;> rcases (pr V).mp right with rfl|rfl
  · left
    exact Z.1.eq_of_same_members _ _ fun x => (join x).trans or_self_iff
  · right
    exact Z.1.eq_of_same_members _ _ fun x => (join x).trans (or_iff_right (empty x))
  · right
    exact Z.1.eq_of_same_members _ _ fun x => (join x).trans (or_iff_left (empty x))
  right
  exact Z.1.eq_of_same_members _ _ fun x => (join x).trans or_self_iff

include Z in
theoremₛ subsingleton_laws (win : Windows_d M w P C E) (cells : HasCells M w P C)
    (sub : M.MemberSubset X P) (one : ∀ x, M.mem x X → ∀ y, M.mem y X → x = y) :
    AllLaws_d M w P C E D L A z o d X := by
  have empty := win.2.2.1
  have ec := win.2.2.2.1
  refine ⟨sub,fun t prob => ⟨sub,fun j hj => ?_⟩⟩
  obtain_dep ⟨k,hk,thin⟩ := prob.2.2.2 j hj
  have te : ThinCell_d M k E := fun x h => (empty x h).elim
  have cover : ∃ W, M.mem W C ∧ ThinCell_d M k W ∧ M.MemberSubset X W := by
    by_cases ex : ∃ x, M.mem x X
    · obtain_dep ⟨x,hx⟩ := ex
      obtain_dep ⟨W,c,i,n⟩ := cells k hk _ (sub x hx)
      exact ⟨W,c,n,fun y hy => (one x hx y hy) ▸ i⟩
    exact ⟨E,ec,te,fun x hx => (ex ⟨x,hx⟩).elim⟩
  obtain_dep ⟨W,c,n,s⟩ := cover
  obtainₛ R,pr := ⟪{E,W}⟫
  refine ⟨R,(pr _).mpr (.inl rfl),two_cells_join Z empty pr,?_,?_⟩
  · intro V m hV
    rcases (pr V).mp hV with rfl|rfl
    · exact thin _ m te
    exact thin _ m n
  intro x _ hx
  exact ⟨W,c,(pr _).mpr (.inr rfl),s x hx⟩

include Z in
theoremₛ bad_singletons (g : MeasureIdeals_d M w P C E D L A z o d t N K)
    (win : Windows_d M w P C E) (cells : HasCells M w P C)
    (p : Probability_d M w P C D L A z o d t) (bad : BadFamily_d M N H) :
    ∃ F, BadFamily_d M K F := by
  obtain_dep ⟨h,X,un,out⟩ := bad
  have sub : M.MemberSubset X P := by
    intro x hx
    obtain_dep ⟨Y,y,k⟩ := (un x).mp hx
    exact ((g.1 Y).mp (h _ y)).1 x k
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ F,a := ⟪Y ∈ Q | ∃ x ∈ X, ∀ y, y ∈ Y ↔ y = x⟫
  refine ⟨F,?_,X,?_,fun e => out ((g.1 X).mpr (((g.2 X).mp e).2 _ p))⟩
  · intro Y l
    obtain_dep ⟨m,x,_,s⟩ := (a Y).mp l
    exact (g.2 Y).mpr (subsingleton_laws Z win cells ((pq _).mp m)
      (fun u b v c => ((s _).mp b).trans ((s _).mp c).symm))
  intro x
  constructor
  · intro hx
    obtainₛ Y,k := ⟪{x}⟫
    exact ⟨Y,(a Y).mpr ⟨(pq Y).mpr (fun y hy => ((k _).mp hy).symm ▸ sub x hx),
      x,hx,k⟩,(k _).mpr rfl⟩
  rintro ⟨Y,e,m⟩
  obtain_dep ⟨_,y,hy,f⟩ := (a _).mp e
  exact ((f _).mp m).symm ▸ hy

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

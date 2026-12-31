import Formalizations.UniversalNull.CardinalLanguage
import Formalizations.UniversalNull.Main
import Formalizations.UniversalNull.FamilyLanguage

/-! Form the ideals by separation on the whole power set. Gather
the fibers of the Haar witness by replacement, retaining the same
internal upper bound on their cardinality. -/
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

theorem edge_entry (x y f : M.Domain) : EdgeRel_d M f x y ↔ Entry_d M x y f :=
  exists_congr fun _ => and_comm

include Z in
theoremₛ collect_ideals (w P C E D L A z o d t : M.Domain) :
    ∃ N K, MeasureIdeals_d M w P C E D L A z o d t N K := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ N,h := ⟪X ∈ Q | outer_sat_l(w,P,C,E,D,d,t,X)⟫
  obtainₛ K,g := ⟪X ∈ Q | allLaws_sat_l(w,P,C,E,D,L,A,z,o,d,X)⟫
  exact ⟨N,K,fun X => (h X).trans ⟨And.right,fun e => ⟨(pq _).mpr e.1,e⟩⟩,
    fun X => (g X).trans ⟨And.right,fun e => ⟨(pq _).mpr e.1,e⟩⟩⟩

theoremₛ collect_fibers (I F P : M.Domain) :
    ∃ H, card H I ∧ (∀ Y, M.mem Y H ↔ ∃ i, M.mem i I ∧ FiberSet_d M P F i Y) := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ g,fn,read := ⟪i ∈ I ↦ X ∈ Q | fiberSet_sat_l(P,F,i,X)⟫ using pairs
  case total =>
    intro i _
    obtainₛ X,k := ⟪x ∈ P | edgeRel_sat_l(F,i,x)⟫
    exact ⟨X,k⟩
  case unique =>
    intro i _ X Y a b
    exact Z.1.eq_of_same_members _ _ fun y => (a y).trans (b y).symm
  case bound =>
    intro i X _ k
    exact (pq X).mpr fun y l => ((k y).mp l).1
  obtainₛ H,ran := ⟪ranₛ(g)⟫
  exact ⟨H,family_size Z fn ran,fun Y => (ran Y).trans (exists_congr fun i => read i Y)⟩

include Z in
theoremₛ total_union (g : ∀ Y, M.mem Y H ↔ ∃ i, M.mem i I ∧ FiberSet_d M P F i Y)
    (s : TotalSet_d M P I F X) : M.IsUnionOf X H := by
  intro x
  constructor
  · intro h
    obtain_dep ⟨p,i,a,b⟩ := (s x).mp h
    obtainₛ Y,k := ⟪y ∈ P | edgeRel_sat_l(F,i,y)⟫
    exact ⟨Y,(g Y).mpr ⟨i,a,k⟩,(k _).mpr ⟨p,b⟩⟩
  rintro ⟨Y,k,y⟩
  obtain_dep ⟨i,t,e⟩ := (g Y).mp k
  obtain ⟨p,b⟩ := (e x).mp y
  exact (s x).mpr ⟨p,i,t,b⟩

theoremₛ ordinary_internal_bad (g : MeasureIdeals_d M w P C E D L A z o d t N K)
    (b₀ : HaarBreak_d M w P C E D d t I F) :
    ∃ H, card H I ∧ BadFamily_d M N H := by
  obtain_dep ⟨H,size,k⟩ := collect_fibers Z I F P
  obtain_dep ⟨all,X,sub,h⟩ := b₀
  refine ⟨H,size,?_,X,total_union Z k sub,fun n => h ((g.1 _).mp n)⟩
  intro Y y
  obtain_dep ⟨i,a,f⟩ := (k Y).mp y
  exact (g.1 _).mpr (all i a _ f)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

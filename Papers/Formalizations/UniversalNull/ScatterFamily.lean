import Formalizations.UniversalNull.SingletonCovers
import Formalizations.UniversalNull.InternalFamilies

/-! Scatter a family along an internal injection. Empty fibers are
allowed. Internal cardinal comparisons and unions are used throughout. -/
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

theoremₛ scatter_family (size : card H I) (P : M.Domain) :
    ∃ F, (∀ i X, M.mem i I → FiberSet_d M P F i X →
        (∀ x, ¬ M.mem x X) ∨ ∃ Y, M.mem Y H ∧ ∀ x, M.mem x X ↔ M.mem x P ∧ M.mem x Y) ∧
      (∀ V, M.IsUnionOf V H → M.MemberSubset V P → TotalSet_d M P I F V) := by
  obtain_dep ⟨f,inj⟩ := size
  obtainₛ S,un := ⟪I ∪ P⟫
  obtainₛ F,_graph,k := ⟪i,x ∈ S | ∃ Y ∈ H, entry_sat_l(Y,i,f) ∧ x ∈ Y⟫ using pairs
  have r (i x) (hi : M.mem i I) (hx : M.mem x P) :
      EdgeRel_d M F i x ↔ ∃ Y, M.mem Y H ∧ Entry_d M Y i f ∧ M.mem x Y :=
    (edge_entry _ _ _).trans ((k i x).trans ⟨fun e => e.2.2,
      fun h => ⟨(un i).mpr (.inl hi),(un x).mpr (.inr hx),h⟩⟩)
  refine ⟨F,?_,?_⟩
  · intro i X hi s
    by_cases e : ∃ Y, M.mem Y H ∧ Entry_d M Y i f
    · obtain_dep ⟨Y,hy,a⟩ := e
      refine .inr ⟨Y,hy,fun x => (s x).trans ?_⟩
      apply and_congr_right
      intro hx
      rw [r i x hi hx]
      refine ⟨?_,fun h => ⟨Y,hy,a,h⟩⟩
      rintro ⟨T,_,b,t⟩
      exact (inj.2 T Y i b a) ▸ t
    left
    intro x m
    obtain ⟨p,l⟩ := (s x).mp m
    obtain_dep ⟨Y,a,b,_⟩ := (r i x hi p).mp l
    exact e ⟨Y,a,b⟩
  intro V u sub x
  constructor
  · intro h
    obtain_dep ⟨Y,a,b⟩ := (u x).mp h
    obtain_dep ⟨i,hi,m⟩ := inj.1.2.2 Y a
    exact ⟨sub _ h,i,hi,(r i x hi (sub _ h)).mpr ⟨Y,a,m,b⟩⟩
  rintro ⟨p,i,hi,m⟩
  obtain_dep ⟨Y,a,_,b⟩ := (r i x hi p).mp m
  exact (u x).mpr ⟨Y,a,b⟩

theoremₛ internal_closed (g : MeasureIdeals_d M w P C E D L A z o d t N K)
    (win : Windows_d M w P C E) (cells : HasCells M w P C)
    (closed : UniversalClosed_d M w P C E D L A z o d I) (size : card H I) :
    ¬ BadFamily_d M K H := by
  rintro ⟨small,V,u,out⟩
  obtain_dep ⟨F,k,s⟩ := scatter_family Z size P
  have sub (X) (e : M.mem X H) := ((g.2 _).mp (small X e)).1
  have inc : M.MemberSubset V P := by
    intro x h
    obtain_dep ⟨Y,e,z⟩ := (u _).mp h
    exact sub Y e x z
  apply out
  apply (g.2 _).mpr
  apply closed F _ V (s V u inc)
  intro i hi X l
  rcases k i X hi l with e|⟨Y,b,r⟩
  · exact subsingleton_laws Z win cells (fun x h => (e x h).elim)
      (fun x h => (e x h).elim)
  have eq : X = Y := Z.1.eq_of_same_members _ _ fun x =>
    (r x).trans ⟨And.right,fun h => ⟨sub Y b x h,h⟩⟩
  exact eq.symm ▸ ((g.2 _).mp (small Y b))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

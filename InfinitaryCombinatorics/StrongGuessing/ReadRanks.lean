import StrongGuessStatement
import InfinitaryCombinatorics.Constructible.SquareRows
import InfinitaryCombinatorics.Constructible.DiamondClubs
import InfinitaryCombinatorics.StrongGuessing.Ostaszewski

/-! # Exact ordinal readings of rank, limit and adjacency

A rank map internal to the model has precisely the native order
type of its row. Restrict it to the strict initial segment to read
the position of a single point. No external enumeration is
assumed to belong to the model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.StrongGuessing
open InfinitaryCombinatorics.Jensen.StrongGuessing

universe u v

namespace Ordinals
variable {M : Structure.{v}} (E : Ordinals.{u,v} M)
variable {α β θ δ : Ordinal.{u}} {κ : Cardinal.{u}}
variable {A B C D F P S τ r i : M.Domain}
variable {x y z : θ.ToType}


theorem rank_value (sub : M.MemberSubset C (E.val θ))
    (rank : Or_subset_rank_d (pairs E.zf) C τ r) : τ = E.val (typeLT (E.row θ C)) := by
  have le := E.rank_bound sub rank le_rfl
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP E.zf) rank.1 (E.ordinal (typeLT (E.row θ C)))
    with e|l|l
  · exact e
  · obtain ⟨α,h,rfl⟩ := (E.members _ _).mp l
    exact (h.not_ge (E.type_le (short_of_rank E.zf (fun _ k => k) rank) θ)).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP E.zf) _ (le _ l)).elim

theorem rank_entry (sub : M.MemberSubset C (E.val θ))
    (rank : Or_subset_rank_d (pairs E.zf) C τ r) (e : Rd_entry_d (E.point x) i r) :
    i = E.val (position (E.row θ C) x) := by
  obtain ⟨B,t⟩ := KP.intersection_exists_d (ZF.modelsKP E.zf) C (E.point x)
  have s : M.MemberSubset B (E.val θ) := fun _ h => sub _ ((t _).mp h).1
  obtain ⟨_,_,b⟩ := or_subset_rank_l (pairs E.zf) E.zf (E.ordinal _) s
  have eq := (E.trace_iff sub s x).mp t
  exact ((rank_trace E.zf (E.ordinal _) rank b t e).symm.trans (E.rank_value s b)).trans
    (congrArg (fun U : Set θ.ToType => E.val (typeLT U)) eq)

theorem ordinal_limit_iff : M.IsLimitOrdinal (E.val δ) ↔ Order.IsSuccLimit δ := by
  constructor
  · rintro ⟨_,⟨x,h⟩,co⟩
    obtain ⟨a,l,_⟩ := (E.members _ _).mp h
    refine ⟨fun p => l.not_ge (p l.le),Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
    intro b k
    obtain ⟨y,m,n⟩ := co _ (E.into k)
    obtain ⟨t,lt,rfl⟩ := (E.members _ _).mp m
    exact (Order.succ_le_iff.mpr (E.lt.mp n)).trans_lt lt
  intro h
  refine ⟨E.ordinal _,⟨_,E.into h.bot_lt⟩,?_⟩
  intro x m
  obtain ⟨b,l,rfl⟩ := (E.members _ _).mp m
  exact ⟨_,E.into (h.succ_lt l),E.into (Order.lt_succ _)⟩

theorem point_limit_iff :
    M.IsLimitOrdinal (E.point x) ↔ Limit x := by
  unfold Limit
  rw [← Jensen.Square.limit_iff (E.ordinal θ) (E.point_mem x),← E.row_top θ]
  exact ⟨fun h => E.limit_iff.mpr h.2,fun h => ⟨E.point_mem x,E.limit_iff.mp h⟩⟩

theorem step_iff (sub : M.MemberSubset C (E.val θ)) :
    Step_d C (E.point x) (E.point y) ↔ Step (E.row θ C) x y := by
  refine ⟨fun h => ⟨h.1,h.2.1,E.point_lt.mp h.2.2.1,?_⟩,
    fun h => ⟨h.1,h.2.1,E.point_lt.mpr h.2.2.1,?_⟩⟩
  · intro w m l
    exact le_of_not_gt fun k => h.2.2.2 _ m (E.point_lt.mpr l) (E.point_lt.mpr k)
  intro w m l k
  obtain ⟨t,rfl⟩ := E.points (sub _ m)
  exact (E.point_lt.mp k).not_ge (h.2.2.2 t m (E.point_lt.mp l))

end Ordinals

end InfinitaryCombinatorics.Constructible

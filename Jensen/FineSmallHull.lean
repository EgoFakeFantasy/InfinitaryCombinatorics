import FineSparse

/-! # The hull of a countable seed is countable

Choose an increasing internal sequence of countable sets. The next
set contains all outputs supported by the previous one. Directed
compactness of each finite support closes the union. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C : M.Domain}

variable {Z : M.Models ZF}

theoremₛ union_closed (hw : M.IsOmega ω) (data : Stock_d (pairs Z) ω U s)
    (dir : Directed_d D) (u : M.IsUnionOf X D)
    (step : ∀ Y, M.mem Y D → ∃ T, M.mem T D ∧ Expand_d s Y T) : Shut_d s X := by
  intro e es p q r px z zq
  obtain ⟨Y,yd,py⟩ := dir.compact Z hw (data.read es r).2.2.1
    (fun y yp => (u y).mp (px _ yp))
  obtain ⟨T,td,k⟩ := step Y yd
  exact (u z).mpr ⟨T,td,k e es p q r py z zq⟩

theoremₛ Basis.countable_closed (h : Basis Z ω U B W s) (H : M.Models ZFC)
    (base : Sparse_d (pairs Z) ω B) (top : Sparse_d (pairs Z) ω s)
    (au : M.MemberSubset A U) (small : M.CardinalLessOrEqual (pairs Z) A ω) :
    ∃ X, M.MemberSubset A X ∧ Shut_d B X ∧ Shut_d s X ∧
      M.CardinalLessOrEqual (pairs Z) X ω := by
  let I := pairs Z
  obtain ⟨P,_,pow⟩ := ZFC.cc_all_l I H h.hw U
  obtainₛ R, _rel, edge := ⟪x, y ∈ P | Incl_d(x,y) ∧ Expand_d(B,x,y) ∧ Expand_d(s,x,y)⟫ using I
  have next x (xp : M.mem x P) : ∃ y, M.mem y P ∧ Rd_entry_d x y R := by
    obtain ⟨xu,c⟩ := (pow x).mp xp
    obtain ⟨Y,yu,cy,ey⟩ := base.step H h.hw h.base c
    obtain ⟨T,tu,ct,et⟩ := top.step H h.hw h.top c
    obtainₛ L, add := ⟪x ∪ Y⟫
    obtainₛ N, more := ⟪L ∪ T⟫
    have cl := ZF.countable_union_two_l I Z h.hw c cy add
    have cn := ZF.countable_union_two_l I Z h.hw cl ct more
    have np := (pow N).mpr ⟨fun z zn => ((more z).mp zn).elim
      (fun zl => ((add z).mp zl).elim (xu z) (yu z)) (tu z),cn⟩
    refine ⟨N,np,(edge x N).mpr ⟨xp,np,fun z zx => (more _).mpr
      (Or.inl ((add _).mpr (Or.inl zx))),?_,?_⟩⟩
    · exact fun e he p q r px z zq => (more z).mpr (Or.inl
        ((add z).mpr (Or.inr (ey e he p q r px z zq))))
    · exact fun e he p q r px z zq => (more z).mpr (Or.inr (et e he p q r px z zq))
  obtain ⟨D,ad,dp,dir,cnt,step⟩ := countable_chain H h.hw
    ((pow A).mpr ⟨au,small⟩) next (fun x y e => ((edge x y).mp e).2.2.1)
  obtainₛ X, u := ⟪⋃D⟫
  refine ⟨X,fun x xa => (u _).mpr ⟨A,ad,xa⟩,union_closed h.hw h.base dir u ?_,
    union_closed h.hw h.top dir u ?_,ZFC.countable_union_l I H h.hw cnt u
      (fun Y yd => ((pow Y).mp (dp Y yd)).2)⟩
  · intro Y yd
    obtain ⟨T,td,g⟩ := step Y yd
    exact ⟨T,td,((edge Y T).mp g).2.2.2.1⟩
  · intro Y yd
    obtain ⟨T,td,g⟩ := step Y yd
    exact ⟨T,td,((edge Y T).mp g).2.2.2.2⟩

theoremₛ Basis.countable_hull (h : Basis Z ω U B W s) (H : M.Models ZFC)
    (base : Sparse_d (pairs Z) ω B) (top : Sparse_d (pairs Z) ω s)
    (hull : Hull_d U B s a p q X) (empty : ∀ x, ¬ M.mem x a)
    (fp : Finite_d (pairs Z) ω p) (fq : Finite_d (pairs Z) ω q) :
    M.CardinalLessOrEqual (pairs Z) X ω := by
  obtainₛ A, add := ⟪p ∪ q⟫
  have au : M.MemberSubset A U := fun x hx => hull.1 _ (((add _).mp hx).elim
    (hull.2.1.2.1 x) (hull.2.1.2.2.1 x))
  have fin := ZF.finite_union_l (pairs Z) Z h.hw fp fq add
  obtain ⟨Y,ay,b,t,c⟩ := h.countable_closed H base top au (ZF.finite_countable_l (pairs Z) Z h.hw fin)
  exact count_sub Z c (hull.2.2 Y ⟨fun x hx => (empty _ hx).elim,
    fun x xp => ay _ ((add _).mpr (Or.inl xp)),
    fun x xq => ay _ ((add _).mpr (Or.inr xq)),b,t⟩)

end InfinitaryCombinatorics.Jensen.Fine

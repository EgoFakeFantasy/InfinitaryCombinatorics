import ScheduleFinite

/-! # Witnesses for evaluating the successor queries

In order, select a member outside two given points, an intermediate
member of a union, an ordered pair, a pair with specified second
coordinate, a disagreement with a proposed fiber, an index of a
fiber, and a disagreement between two names. The last phase returns
all three coordinates of a least name. Each test is a formula over
the ground, including at nonstandard indices. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

set_predicate Test_d / test_m (n i x y k a b z) in M :=
  ⟪(num_sat_l[0] (n) ∧ z ∈ i ∧ ¬ Same_d(z,x) ∧ ¬ Same_d(z,y)) ∨
    (num_sat_l[1] (n) ∧ z ∈ i ∧ x ∈ z) ∨
    (num_sat_l[2] (n) ∧ z ∈ i ∧ kpair_sat_l(z,x,y)) ∨
    (num_sat_l[3] (n) ∧ z ∈ i ∧ ∃ c, kpair_sat_l(z,c,x)) ∨
    (num_sat_l[4] (n) ∧ ¬ (z ∈ y ↔ Rd_entry_d(z,x,i))) ∨
    (num_sat_l[5] (n) ∧ z ∈ x ∧ Rd_fiber_d(i,z,y)) ∨
    (num_sat_l[6] (n) ∧ ¬ (Query_d(i,x,y,z) ↔ Query_d(k,a,b,z)))⟫

set_predicate Pick_d / pick_m (U L n i x y k a b z) in M :=
  ⟪z ∈ U ∧ Test_d(n,i,x,y,k,a,b,z) ∧
    ∀ t ∈ U, Test_d(n,i,x,y,k,a,b,t) → Same_d(z,t) ∨ Rd_entry_d(z,t,L)⟫

set_predicate Normal_d / normal_m (U L i x y r s t) in M :=
  ⟪∃ w, Draw_d(U,i,x,y,w) ∧ Low_d(U,L,w,r,s,t)⟫

set_predicate Coords_d / coords_m (U L i x y z) in M :=
  ⟪∃ r s t, Normal_d(U,L,i,x,y,r,s,t) ∧ (Same_d(z,r) ∨ Same_d(z,s) ∨ Same_d(z,t))⟫

set_predicate Act_d / act_m (U L n i x y k a b z) in M :=
  ⟪Pick_d(U,L,n,i,x,y,k,a,b,z) ∨ (num_sat_l[7] (n) ∧ Coords_d(U,L,i,x,y,z))⟫

theoremₛ least_same (o : Order L U) (xu : M.mem x U) (yu : M.mem y U)
    (xy : x = y ∨ Rd_entry_d x y L) (yx : y = x ∨ Rd_entry_d y x L) : x = y :=
  xy.elim id fun a => yx.elim Eq.symm fun b => (o.asymm xu yu a b).elim

theoremₛ Pick_d.unique (p : Pick_d U L n i x y k a b z)
    (q : Pick_d U L n i x y k a b w) (o : Order L U) : z = w :=
  least_same o p.1 q.1 (p.2.2 _ q.1 q.2.1) (q.2.2 _ p.1 p.2.1)

theoremₛ pick_ex (Z : M.Models ZF) (o : Order L U) (zu : M.mem z U)
    (h : Test_d n i x y k a b z) : ∃ w, Pick_d U L n i x y k a b w := by
  obtainₛ D, r := ⟪t ∈ U | Test_d(n,i,x,y,k,a,b,t)⟫
  obtain ⟨w,wd,m⟩ := o.least D (fun _ v => ((r _).mp v).1) ⟨z,(r _).mpr ⟨zu,h⟩⟩
  obtain ⟨u,t⟩ := (r w).mp wd
  exact ⟨w,u,t,fun v vu c => m v ((r _).mpr ⟨vu,c⟩)⟩

theoremₛ normal_ex (Z : M.Models ZF) (o : Order L U)
    (iu : M.mem i U) (xu : M.mem x U) (yu : M.mem y U) :
    ∃ r s t, Normal_d U L i x y r s t := by
  obtain ⟨w,d⟩ := draw_ex Z U i x y
  obtain ⟨V,h⟩ := next_ex Z U
  obtain ⟨r,s,t,b⟩ := low_ex Z o h ((h w).mpr ⟨i,x,y,iu,xu,yu,d⟩)
  exact ⟨r,s,t,w,d,b⟩

theoremₛ Normal_d.unique (h : Normal_d U L i x y r s t) (Z : M.Models ZF)
    (o : Order L U) (g : Normal_d U L i x y m p q) : r = m ∧ s = p ∧ t = q := by
  obtain ⟨w,d,b⟩ := h
  obtain ⟨v,a,c⟩ := g
  obtain rfl := d.unique Z a
  exact b.unique c o

theoremₛ Act_d.bound (h : Act_d U L n i x y k a b z) : M.mem z U := by
  rcases h with p|⟨_,r,s,t,⟨_,_,u⟩,rfl|rfl|rfl⟩
  · exact p.1
  · exact u.1.1
  · exact u.1.2.1
  exact u.1.2.2.1

theoremₛ tiny_three (Z : M.Models ZF) (hw : M.IsOmega ω) (x y z : M.Domain) :
    Tiny Z ω (fun w => w = x ∨ w = y ∨ w = z) :=
  (tiny_single Z hw x).union hw ((tiny_single Z hw y).union hw (tiny_single Z hw z))

theoremₛ act_tiny (Z : M.Models ZF) (hw : M.IsOmega ω) (o : Order L U)
    (n i x y k a b : M.Domain) : Tiny Z ω (Act_d U L n i x y k a b) := by
  refine Tiny.union ?_ hw ?_
  · apply tiny_one Z hw
    exact fun _ _ p q => p.unique q o
  classical
  by_cases u : ∃ r s t, Normal_d U L i x y r s t
  · obtain ⟨r,s,t,h⟩ := u
    apply (tiny_three Z hw r s t).sub
    rintro _ ⟨_,_,_,_,g,e⟩
    obtain ⟨rfl,rfl,rfl⟩ := h.unique Z o g
    exact e
  exact (tiny_single Z hw ω).sub fun _ ⟨_,_,_,_,g,_⟩ => (u ⟨_,_,_,g⟩).elim


end InfinitaryCombinatorics.Jensen.Fine

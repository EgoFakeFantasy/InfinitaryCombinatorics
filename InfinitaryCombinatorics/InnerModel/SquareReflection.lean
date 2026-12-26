import InfinitaryCombinatorics.InnerModel.CoreCoding
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! # Absoluteness of a fixed short square graph

For any full transitive embedding of ZF models, shortness descends by
computing the order type of the row in the source and bounding its image
in the target. Neither the target rank map nor its power set is pulled
back. The graph itself is unchanged in both directions.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.System
open InfinitaryCombinatorics.Jensen.Thinning InfinitaryCombinatorics.Jensen.Width
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Ideal
universe v

def SquareGraph (a t F : M.Domain) : Prop :=
  ∃ S, Limits t S ∧ ShortSystem a t S F

variable {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
variable {a t F C b r d : M.Domain}
include Z W inj full

/-- The subset-rank graph is transported with its exact range. -/
theoremₛ transportRank (rank : Or_subset_rank_d (pairs Z) C d r) :
    Or_subset_rank_d (pairs W) (e C) (e d) (e r) := by
  have mem {x y} := KP.kp_mem_image_l e inj full (x := x) (a := y)
  refine ⟨(KP.kp_ord_image_l k l e inj full).mp rank.1,
    KP.kp_bijection_image_l k l e inj full rank.2.1, fun x i xi j => ?_⟩
  obtain_dep ⟨s, u, rfl, rfl, su⟩ := KP.kp_edge_reflect_l k l e inj full rank.2.1.1.1.1.1 xi
  constructor
  · intro ju
    obtain_dep ⟨v, vu, rfl⟩ := (full u j).mp ju
    obtain_dep ⟨y, yc, ys, yv⟩ := (rank.2.2 s u su v).mp vu
    exact ⟨e y, mem.mpr yc, mem.mpr ys, KP.kp_edge_image_l k l e inj full yv⟩
  · rintro ⟨y, yc, ys, yj⟩
    obtain_dep ⟨z, v, rfl, rfl, zv⟩ := KP.kp_edge_reflect_l k l e inj full rank.2.1.1.1.1.1 yj
    exact mem.mpr ((rank.2.2 s u su v).mpr ⟨z, mem.mp yc, mem.mp ys, zv⟩)

theoremₛ reflectShort (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (sub : M.MemberSubset C b) (short : Short (e a) (e C)) : Short a C := by
  obtain_dep ⟨d, r, rank⟩ := or_subset_rank_l (pairs Z) Z ob sub
  have bound := rank_le W ((KP.kp_ord_image_l k l e inj full).mp oa) short
    (transportRank Z W e inj full rank)
  exact short_of_rank Z (fun i h => (KP.kp_mem_image_l e inj full).mp
    (bound _ ((KP.kp_mem_image_l e inj full).mpr h))) rank

/-- The limit domain is recalculated in each model. -/
theoremₛ squareGraph_iff (oa : M.IsOrdinal a) (ot : M.IsOrdinal t) :
    SquareGraph a t F ↔ SquareGraph (e a) (e t) (e F) := by
  constructor
  · rintro ⟨S, lim, sq⟩
    exact transfer_graph Z W e inj full oa ot lim sq
  rintro ⟨T, tm, P, pow, fn, rows⟩
  obtain_dep ⟨S, sm⟩ := limits Z t ot
  obtainₛ Q, qp := ⟪𝒫(t)⟫
  have mem {x y} := KP.kp_mem_image_l e inj full (x := x) (a := y)
  have ee {x y} := transportEntry k l e inj full x y F
  have oo := (KP.kp_ord_image_l k l e inj full).mp ot
  have dom (x) : M.mem x S ↔ N.mem (e x) T := by
    rw [sm, tm]
    constructor
    · intro h
      have lt := mem.mpr h.1
      exact (limit_iff oo lt).mpr
        ((KP.kp_limit_image_l k l e inj full).mp ((limit_iff ot h.1).mp h))
    · intro h
      have lt := mem.mp h.1
      exact (limit_iff ot lt).mpr
        ((KP.kp_limit_image_l k l e inj full).mpr ((limit_iff oo h.1).mp h))
  have row {x y} (xy : Rd_entry_d x y F) := rows _ _ (ee.mp xy)
  have cod {x y} (xy : Rd_entry_d x y F) : M.mem y Q := by
    have xt := ((sm x).mp ((dom x).mpr (fn.bound_l (ee.mp xy)).1)).1
    exact (qp y).mpr fun z zy => ot.transitive x xt z (mem.mp ((row xy).1.1 _ (mem.mpr zy)))
  refine ⟨S, sm, Q, qp, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p pf
    obtain_dep ⟨x, _, y, _, pair⟩ := fn.1 _ (mem.mpr pf)
    obtain_dep ⟨i, j, ij, rfl, rfl⟩ := image_kpair_pull_l k W.1 e inj full pair
    exact ⟨i, (dom i).mpr (fn.bound_l ⟨e p, pair, mem.mpr pf⟩).1, j, cod ⟨p, ij, pf⟩, ij⟩
  · intro x xs
    obtain_dep ⟨y, _, xy⟩ := fn.2.1 _ ((dom x).mp xs)
    obtain_dep ⟨i, j, ij, ix, rfl⟩ := image_entry_pull_l k W.1 e inj full xy
    have eq := inj ix
    subst i
    exact ⟨j, cod ij, ij⟩
  · intro x _ y _ z _ xy xz
    exact inj ((fn0_function_l l fn).1.2 _ _ _ (ee.mp xy) (ee.mp xz))
  · intro x y xy
    have xt := ((sm x).mp ((dom x).mpr (fn.bound_l (ee.mp xy)).1)).1
    obtain_dep ⟨club, short, coh⟩ := row xy
    have cl := club_iff.mpr ((oc_club_transfer_l e inj full x y).mp (club_iff.mp club))
    refine ⟨cl, reflectShort Z W e inj full oa (ot.mem xt) cl.1 short, ?_⟩
    intro z acc
    have zx := mem.mpr acc.1
    have zacc := (acc_iff zx).mpr ((oc_acc_transfer_l e inj full y z).mpr ((acc_iff acc.1).mp acc))
    obtain_dep ⟨zt, cut⟩ := coh _ zacc
    refine ⟨(dom z).mpr zt, fun B zb p => ?_⟩
    exact mem.symm.trans ((cut _ (ee.mp zb) (e p)).trans (and_congr mem mem))

end InfinitaryCombinatorics.DoddJensen

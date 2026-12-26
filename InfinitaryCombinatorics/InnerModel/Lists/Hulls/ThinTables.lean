import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWeakPreimage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredPair
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalBound

/-! # Weak closure tables below the first Skolem grade

Only the three bounded operations used by weak condensation are tabulated here.
最低级 Skolem 壳以下，只作切取、最小成员和最小生成包三张表。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {γ α η θ τ ρ : M.Domain}

open scoped YesMetaZFC.Tactic.Slim

theoremₛ pick_delta {n} (X L x y : Term n) : (ra_pick_m X L x y).IsDelta0 :=
  .conj (.mem ..) (.conj (.disj (.mem ..) (.conj (num0_delta_l ..) (.atom ..)))
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (.disj (.mem ..)
      (.conj (num0_delta_l ..) (.atom ..)))))))

theoremₛ box_min_delta {n} (A X L x y : Term n) : (ra_box_min_m A X L x y).IsDelta0 :=
  .conj (.mem ..) (.conj (ra_box_delta_l ..)
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (ra_box_delta_l ..)))))

variable (ord : Ra_ordered_d A X L) (loc : Rd_local_d X Y)
include Z ord

theoremₛ least_member_unique (first : Ra_pick_d X L x y)
    (second : Ra_pick_d X L x z) : y = z :=
  rw_fiber_min_unique_l k (f := fun v t => M.mem v t ∨ (Num_d 0 t ∧ v = t))
    (x := x) (ord.well_l Z) first second

theoremₛ least_box_unique (first : Ra_box_min_d A X L x y)
    (second : Ra_box_min_d A X L x z) : y = z :=
  rw_fiber_min_unique_l k (f := fun v t => Ra_box_d A t v)
    (x := x) (ord.well_l Z) first second

include loc
theoremₛ thin_cut_table (ay : Rd_enclosed_d Y A) :
    ∃ F, M.mem F Y ∧ Fn0_d X X F ∧ ∀ x y, Rd_entry_d x y F → Ra_cut_d A x y := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ set! (x y A) ⟪⌜ra_cut_m⌝ₚ(A,x,y)⟫
    delta0 := deltaₛ ra_cut_delta_l .. }
  let e : Env M 1 := ⟨fun _ => A,fun _ => X⟩
  refine loc.function_l k φ e (fun _ => ay) (P := Ra_cut_d A)
    (fun _ _ _ _ => readₛ ra_cut_sat_l ..) ?_
    (fun _ _ _ _ _ _ c d => ra_cut_unique_l Z.1 c d)
  intro x xx
  haveₛ⟨y,cut⟩ := ra_cut_exists_l k A x
  exact ⟨y,(ord.closed_l Z).2 x xx y cut,cut⟩

theoremₛ thin_pick_table (ly : Rd_enclosed_d Y L) :
    ∃ F, M.mem F Y ∧ Fn0_d X X F ∧ ∀ x y, Rd_entry_d x y F → Ra_pick_d X L x y := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ set! (x y X L) ⟪⌜ra_pick_m⌝ₚ(X,L,x,y)⟫
    delta0 := deltaₛ pick_delta .. }
  let e : Env M 2 := ⟨Fin.cases X (fun _ => L),fun _ => X⟩
  refine loc.function_l k φ e (by rowₛ [loc.self_l k,ly]) (P := Ra_pick_d X L)
    (fun _ _ _ _ => readₛ ra_pick_sat_l k.1 ..) ?_
    (fun _ _ _ _ _ _ c d => least_member_unique Z ord c d)
  intro x xx
  haveₛ⟨y,pick⟩ := ord.pick_l Z xx
  exact ⟨y,pick.1,pick⟩

theoremₛ thin_box_table (hw : M.IsOmega w) (ay : Rd_enclosed_d Y A)
    (ly : Rd_enclosed_d Y L) :
    ∃ F, M.mem F Y ∧ Fn0_d X X F ∧ ∀ x y, Rd_entry_d x y F → Ra_box_min_d A X L x y := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ set! (x y A X L) ⟪⌜ra_box_min_m⌝ₚ(A,X,L,x,y)⟫
    delta0 := deltaₛ box_min_delta .. }
  let e : Env M 3 := ⟨Fin.cases A (Fin.cases X (fun _ => L)),fun _ => X⟩
  refine loc.function_l k φ e (by rowₛ [ay,loc.self_l k,ly]) (P := Ra_box_min_d A X L)
    (fun _ _ _ _ => readₛ ra_box_min_sat_l k ..) ?_
    (fun _ _ _ _ _ _ c d => least_box_unique Z ord c d)
  intro x xx
  haveₛ⟨y,box⟩ := ord.box_l Z hw xx
  exact ⟨y,box.1,box⟩

end InfinitaryCombinatorics.DoddJensen.Guessing

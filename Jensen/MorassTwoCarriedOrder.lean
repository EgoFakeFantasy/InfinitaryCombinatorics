import MorassTwoMobileSegment

/-! # The internal well-order of transported paths

All paths following the chosen maps from some mark form a closed
well-ordered family. The proof uses no choice. For the size estimate
we use regularity and the internal widths of the marked rows.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate Carriers_d / morassTwoCarriers_m (D θ S R P) in M :=
  ⟪∀ p, p ∈ P ↔ Carried_d(D,θ,S,R,p)⟫

set_predicate FrozenOrder_d / morassTwoFrozenOrder_m () in M :=
  ⟪∀ D θ S R, Transport_d(D,θ,S,R) → FrozenGaps_d(S,R) →
    ∃ P, Carriers_d(D,θ,S,R,P) ∧ Family_d(D,θ,P)⟫

theoremₛ Carried_d.path (e : Carried_d D θ S R p) : Path_d D θ p := by
  obtain ⟨_,h⟩ := e
  exact h.1

theoremₛ carriers_ex (Z : M.Models ZF) (D θ S R : M.Domain) :
    ∃ P, Carriers_d D θ S R P := by
  obtain ⟨W,h⟩ := path_set Z D θ
  obtainₛ P, r := ⟪p ∈ W | Carried_d(D,θ,S,R,p)⟫
  exact ⟨P,fun p => (r _).trans ⟨And.right,fun a => ⟨(h p).mpr a.path,a⟩⟩⟩

set_predicate CarrierMin_d / morassTwoCarrierMin_m (D θ S R) in M :=
  ⟪∀ A, (∀ p ∈ A, Carried_d(D,θ,S,R,p)) → (∃ p, p ∈ A) →
    ∃ p ∈ A, ∀ q ∈ A, UnderPath_d(D,p,q)⟫

namespace Transport
variable (ctx : Transport Z D θ S R)
include ctx

theoremₛ line_of_minimum (least : CarrierMin_d D θ S R) (c : Carriers_d D θ S R P) :
    Line Z D θ P := by
  refine ⟨ctx.toLimit,?_,fun {_} h => ((c _).mp h).path,?_,?_,?_⟩
  · obtain ⟨_,lt⟩ := ctx.lim.2.1
    obtain ⟨i,is',_⟩ := ctx.cofinal _ lt
    have it := ctx.sub _ is'
    obtain ⟨_,_,d⟩ := ctx.cell it
    obtain ⟨_,x⟩ := (ctx.row it d).2.1
    obtain ⟨_,r,_⟩ := ctx.carried is' ⟨_,_,d,x⟩
    exact ⟨_,(c _).mpr ⟨i,r⟩⟩
  · intro p q mq hp l
    obtain ⟨_,h⟩ := (c q).mp mq
    obtain ⟨_,_,_,r,_⟩ := h.under ctx hp l
    exact (c p).mpr ⟨_,r⟩
  · exact fun {_ _} a b => ((c _).mp a).compare ctx ((c _).mp b)
  exact fun _ sub => least _ (fun p d => (c p).mp (sub _ d))

theoremₛ line (freeze : FrozenGaps_d S R) (c : Carriers_d D θ S R P) :
    Line Z D θ P :=
  ctx.line_of_minimum (fun _ => ctx.minimum freeze) c

theoremₛ small (c : Carriers_d D θ S R P) (base : Base Z ω κ) (tk : M.mem θ κ)
    (width : NarrowLevels_d D θ κ) : Few_d (pairs Z) κ P := by
  let ρ : Env M 4 := (⟨fun _ => D,fun _ => D⟩ : Env M 1) |>.push θ |>.push S |>.push R
  let φ : BinarySchema 4 :=
    {code := closedₛ morassTwoRider_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read i p : φ.denote ρ i p ↔ Rider_d D θ S R i p :=
    readₛ morassTwoRider_sat_l Z.1 ..
  apply base.cover φ ρ (few_mem Z tk)
  · intro i it X cut
    obtain ⟨u,_,d⟩ := ctx.cell it
    have rider {p} (m : M.mem p X) := (read _ _).mp ((cut _).mp m).2
    let I := pairs Z
    obtainₛ F, fn, graph := ⟪p ∈ X ↦ x ∈ u | rd_entry0_sat_l(i,x,p)⟫ using I
    case total => exact fun _ m => (rider m).1.get it
    case unique => exact fun _ m _ _ => (rider m).1.eq
    case bound => exact fun _ _ m t => ctx.point it d ((rider m).1.point t)
    refine ⟨u,width _ it _ _ d,F,fn,?_⟩
    intro p q x a b
    obtain ⟨px,s⟩ := (graph _ _).mp a
    obtain ⟨qx,t⟩ := (graph _ _).mp b
    exact (rider px).unique ctx (rider qx) s t
  intro p mp
  obtain ⟨i,h⟩ := (c p).mp mp
  exact ⟨i,ctx.sub _ h.2.1,(read _ _).mpr h⟩

end Transport

def frozenOrder : Sentence := ⟨morassTwoFrozenOrder_m,morassTwoFrozenOrder_m_freeClosed⟩

theoremₛ frozenOrder_models (Z : M.Models ZF) : M.SatisfiesSentence frozenOrder := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoFrozenOrder_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D θ S R h freeze
  obtain ⟨P,c⟩ := carriers_ex Z D θ S R
  have l := ((transport_iff Z).mp h).line freeze c
  exact ⟨P,c,l.inhabited,fun _ => l.path,fun _ _ => l.closed,
    fun _ x _ => l.cmp x,l.least⟩

theoremₛ frozenOrder_derives : Derives ZF frozenOrder :=
  of_models .extensionality fun _ => frozenOrder_models

theoremₛ frozenOrder_in_L_derives : Derives ZF (inL frozenOrder) :=
  in_L _ fun _ h => frozenOrder_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo

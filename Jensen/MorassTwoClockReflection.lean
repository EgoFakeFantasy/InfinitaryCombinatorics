import MorassTwoClockHeadMap

/-! # A simultaneous table of original endpoints

Internal replacement collects the second list at every clock
time. It involves no choice of a connecting map between pairs
of times. At the same time each stem meets the entire list.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate EndpointRow_d / morassTwoEndpointRow_m (C κ F ξ q p j s) in M :=
  ⟪∃ b σ A m, rd_entry0_sat_l(j,b,p) ∧ Cell_d(C,j,σ,A) ∧ Map_d(C,j,κ,m) ∧
    EndpointList_d(F,b,ξ,σ,m,q,s)⟫

set_predicate EndpointTable_d / morassTwoEndpointTable_m (C κ F ξ q p S) in M :=
  ⟪(∃ X, fn0_sat_l(κ,X,S)) ∧ ∀ j s, rd_entry0_sat_l(j,s,S) ↔ EndpointRow_d(C,κ,F,ξ,q,p,j,s)⟫

structure ClockEndpoints (Z : M.Models ZF) (κ θ γ Γ C F N ξ d g q p : M.Domain) : Prop where
  ctx : Timing Z κ γ F N ξ q
  plan : TerminalPlan_d κ θ γ Γ C
  leg : Leg_d F κ ξ d
  old : RowMark_d F κ γ g
  mul : Product_d g d q
  clock : SlotClock_d C κ F ξ q p

namespace ClockEndpoints
variable (w₀ : ClockEndpoints Z κ θ γ Γ C F N ξ d g q p)
include w₀

theoremₛ read (h : EndpointRow_d C κ F ξ q p j s) (jb : Rd_entry_d j b p)
    (cj : Cell_d C j σ A) (u : Map_d C j κ m) : EndpointList_d F b ξ σ m q s := by
  obtain ⟨_,_,_,_,e,c,l,v⟩ := h
  obtain rfl := w₀.clock.1.eq e jb
  obtain rfl := (w₀.plan.2.1.rows.eq u.1 c cj).1
  obtain rfl := w₀.plan.2.2.1.unique w₀.plan.1.predecessor_mem l u
  exact v

theoremₛ unique (h : EndpointRow_d C κ F ξ q p j s)
    (h' : EndpointRow_d C κ F ξ q p j t) : s = t := by
  obtain ⟨_,_,_,_,jb,cj,u,v⟩ := h
  obtain ⟨_,ck⟩ := w₀.plan.2.2.2
  exact v.unique (w₀.read h' jb cj u) w₀.ctx
    (w₀.plan.2.2.1.arrow w₀.plan.1.predecessor_mem cj ck u)

theoremₛ row (jk : M.mem j κ) :
    ∃ s, EndpointRow_d C κ F ξ q p j s ∧ ∀ b f, Rd_entry_d j b p →
      Stem_d F κ ξ d b f → HitsMarks_d s f := by
  obtain ⟨_,jb⟩ := w₀.clock.1.get jk
  obtain ⟨_,_,cj⟩ := w₀.plan.2.1.rows.cell jk
  have last := w₀.plan.1.predecessor_mem
  obtain ⟨_,ck⟩ := w₀.plan.2.2.2
  obtain ⟨_,u⟩ := w₀.plan.2.2.1.leg last jk
  obtain ⟨_,v,hits⟩ := endpoint_list w₀.ctx w₀.old w₀.leg w₀.mul
    (w₀.clock.2.1 _ _ jb) (w₀.clock.1.fn.bound_l jb).2 (w₀.plan.2.2.1.arrow last cj ck u)
  refine ⟨_,⟨_,_,_,_,jb,cj,u,v⟩,?_⟩
  intro b f e
  obtain rfl := w₀.clock.1.eq jb e
  exact hits _

theoremₛ table : ∃ S, EndpointTable_d C κ F ξ q p S := by
  let I := pairs Z
  obtainₛ X, _x, S, fn, read := ⟪j ∈ κ ↦ s | EndpointRow_d(C,κ,F,ξ,q,p,j,s)⟫ using I
  case total =>
    intro j jk
    obtain ⟨_,u,_⟩ := w₀.row jk
    exact ⟨_,u⟩
  case unique => exact fun _ _ _ _ => w₀.unique
  refine ⟨S,⟨X,fn0_of_function_l (ZF.modelsKP Z) fn⟩,fun j s =>
    (read _ _).trans ⟨And.right,?_⟩⟩
  intro h
  obtain ⟨_,_,_,_,_,_,m,_⟩ := id h
  exact ⟨m.1,h⟩

end ClockEndpoints

end InfinitaryCombinatorics.Jensen.MorassTwo

import MorassTwoTipDiagram

/-! # Adjoining a bound to an ordinal embedding

An ordinary arrow f : a → b can act on the last point of row a
by any t ≤ b strictly above every f(x). Its action on levels sends
a to b regardless of that choice. The two actions agree below a.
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

set_predicate CapValue_d / morassTwoCapValue_m (a f t x y) in M :=
  ⟪rd_entry0_sat_l(x,y,f) ∨ (Same_d(x,a) ∧ Same_d(y,t))⟫

set_predicate Cap_d / morassTwoCap_m (a b f t) in M :=
  ⟪Arrow_d(a,b,f) ∧ Le_d(t,b) ∧ ∀ x y, rd_entry0_sat_l(x,y,f) → y ∈ t⟫

theoremₛ full_cap (p : Arrow_d a b f) : Cap_d a b f b :=
  ⟨p,.inl rfl,fun _ _ e => (p.fn.bound_l e).2⟩

theoremₛ CapValue_d.top : CapValue_d a f t a t := .inr ⟨rfl,rfl⟩

theoremₛ CapValue_d.proper (e : CapValue_d a f t x y) (Z : M.Models ZF) (xa : M.mem x a) :
    Rd_entry_d x y f := by
  rcases e with e|⟨rfl,_⟩
  · exact e
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ xa).elim

namespace Cap_d
variable (cap : Cap_d a b f t)
include cap

theoremₛ get (xa : Le_d x a) : ∃ y, CapValue_d a f t x y := by
  rcases xa with rfl|l
  · exact ⟨_,.top⟩
  obtain ⟨_,p⟩ := cap.1.get l
  exact ⟨_,.inl p⟩

theoremₛ input (e : CapValue_d a f t x y) : Le_d x a :=
  e.elim (fun p => .inr (cap.1.fn.bound_l p).1) (fun p => .inl p.1)

theoremₛ output (e : CapValue_d a f t x y) : Le_d y t :=
  e.elim (fun p => .inr (cap.2.2 _ _ p)) (fun p => .inl p.2)

theoremₛ bound (e : CapValue_d a f t x y) : Le_d y b :=
  e.elim (fun p => .inr (cap.1.fn.bound_l p).2) (fun p => p.2.symm ▸ cap.2.1)

theoremₛ value (Z : M.Models ZF) (e : CapValue_d a f t x y) (d : CapValue_d a f t x z) :
    y = z := by
  rcases e with e|⟨rfl,rfl⟩
  · exact cap.1.eq e (d.proper Z (cap.1.fn.bound_l e).1)
  rcases d with d|⟨_,eq⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (cap.1.fn.bound_l d).1).elim
  exact eq.symm

theoremₛ strict (Z : M.Models ZF) (oa : M.IsOrdinal a) (e : CapValue_d a f t x u)
    (d : CapValue_d a f t y v) (xy : M.mem x y) : M.mem u v := by
  rcases d with d|⟨rfl,rfl⟩
  · rcases e with e|⟨rfl,_⟩
    · exact (cap.1.strict e d).mp xy
    have ey := (cap.1.fn.bound_l d).1
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (oa.transitive _ ey _ xy)).elim
  exact cap.2.2 _ _ (e.proper Z xy)

theoremₛ mono (Z : M.Models ZF) (oa : M.IsOrdinal a) (e : CapValue_d a f t x u)
    (d : CapValue_d a f t y v) (xy : Le_d x y) : Le_d u v := by
  rcases xy with rfl|l
  · exact .inl (cap.value Z e d)
  exact .inr (cap.strict Z oa e d l)

theoremₛ reflect (Z : M.Models ZF) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (e : CapValue_d a f t x u) (d : CapValue_d a f t y v) (uv : M.mem u v) : M.mem x y :=
  Le_d.lt_of_not_rev Z ((cap.input e).ord oa) ((cap.input d).ord oa)
    fun p => (cap.mono Z oa d e p).not_lt Z ((cap.bound e).ord ob) uv

theoremₛ reflect_le (Z : M.Models ZF) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (e : CapValue_d a f t x u) (d : CapValue_d a f t y v) (uv : Le_d u v) : Le_d x y := by
  by_cases h : Le_d x y
  · exact h
  exact (uv.not_lt Z ((cap.bound d).ord ob) (cap.strict Z oa d e
    (Le_d.lt_of_not_rev Z ((cap.input d).ord oa) ((cap.input e).ord oa) h))).elim

theoremₛ under (Z : M.Models ZF) (oa : M.IsOrdinal a) (e : CapValue_d a f t x u)
    (d : CapValue_d a f b i j) (xi : Le_d x i) : Le_d u j := by
  rcases d with d|⟨rfl,rfl⟩
  · exact cap.mono Z oa e (.inl d) xi
  exact cap.bound e

end Cap_d

end InfinitaryCombinatorics.Jensen.MorassTwo

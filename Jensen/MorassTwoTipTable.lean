import MorassTwoTip

/-! # The registry of all movable endpoints

Every row contains precisely the maps indexed by the closed interval
from the source height to the target height. Replacement constructs
the table without choosing representatives for any class.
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

set_predicate TipCell_d / morassTwoTipCell_m (j w A) in M :=
  ⟪Formula.satisfies_isSuccessor_iff(w,j) ∧ (∀ z ∈ A, ∃ i f, kpair_sat_l(z,i,f)) ∧
    ∀ i f, rd_entry0_sat_l(i,f,A) ↔ i ∈ j ∧ TipLeg_d(i,j,f)⟫

set_predicate TipTable_d / morassTwoTipTable_m (D H) in M :=
  ⟪Table_d(D,H) ∧ ∀ j ∈ H, ∀ w A, Cell_d(D,j,w,A) → TipCell_d(j,w,A)⟫

theoremₛ tip_cell (Z : M.Models ZF) (oh : M.IsOrdinal H) (jh : M.mem j H) :
    ∃ w A, TipCell_d j w A := by
  let I := pairs Z
  obtain ⟨w,_,sw⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (oh.mem jh)
  obtainₛ P, prod := ⟪H × H⟫ using I
  obtainₛ B, pow := ⟪𝒫(P)⟫
  obtainₛ X, un := ⟪H ∪ B⟫
  obtainₛ A, rel, read := ⟪i, f ∈ X | i ∈ j ∧ TipLeg_d(i,j,f)⟫ using I
  refine ⟨w,A,sw,rel.1,fun i f => (read _ _).trans ⟨fun a => a.2.2,fun h => ⟨?_,?_,h⟩⟩⟩
  · exact (un _).mpr (.inl (oh.transitive _ jh _ h.1))
  obtain ⟨ij,t,it,tj,d⟩ := h
  refine (un _).mpr (.inr ((pow _).mpr ?_))
  intro z m
  obtain ⟨x,y,q⟩ := d.1 _ m
  have e : Rd_entry_d x y f := ⟨z,q,m⟩
  exact (prod _).mpr ⟨_,(d.input e).inside oh (oh.transitive _ jh _ ij),_,
    (d.output it (tj.ord (oh.mem jh)) e).inside oh (tj.inside oh jh),q⟩

theoremₛ TipCell_d.eq (c₀ : TipCell_d j w A) (Z : M.Models ZF) (d : TipCell_d j v B) :
    w = v ∧ A = B := by
  have e i f := (c₀.2.2 i f).trans (d.2.2 i f).symm
  exact ⟨same_successor Z c₀.1 d.1,Z.1.eq_of_same_members _ _ fun z =>
    ⟨relation_subset Z c₀.2.1 (fun _ _ => (e _ _).mp) z,
      relation_subset Z d.2.1 (fun _ _ => (e _ _).mpr) z⟩⟩

theoremₛ tip_table (Z : M.Models ZF) (oh : M.IsOrdinal H) : ∃ D, TipTable_d D H := by
  let I := pairs Z
  obtainₛ X, _range, D, fn, read := ⟪j ∈ H ↦ z | ∃ w A,
    kpair_sat_l(z,w,A) ∧ TipCell_d(j,w,A)⟫ using I
  case total =>
    intro j jh
    obtain ⟨w,A,c⟩ := tip_cell Z oh jh
    obtain ⟨_,t⟩ := I.total w A
    exact ⟨_,_,_,t,c⟩
  case unique =>
    rintro j _ z z' ⟨_,_,q,c⟩ ⟨_,_,u,d⟩
    obtain ⟨rfl,rfl⟩ := c.eq Z d
    exact kpair_unique_l M Z.1 q u
  have e {j w A} (c : Cell_d D j w A) : TipCell_d j w A := by
    obtain ⟨_,t,h⟩ := c
    obtain ⟨_,_,_,q,m⟩ := (read _ _).mp t
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h q
    exact m
  refine ⟨D,⟨?_,fun _ _ _ _ _ _ a b => (e a).eq Z (e b)⟩,fun _ _ _ _ => e⟩
  intro j jh
  obtain ⟨_,_,t⟩ := fn.2.2 _ jh
  obtain ⟨_,w,A,q,_⟩ := (read _ _).mp t
  exact ⟨w,A,_,t,q⟩

structure TipRows (Z : M.Models ZF) (D H : M.Domain) : Prop where
  ord : M.IsOrdinal H
  table : TipTable_d D H

namespace TipRows
variable (ctx : TipRows Z D H)
include ctx

theoremₛ cell (jh : M.mem j H) : ∃ w A, Cell_d D j w A := ctx.table.1.cell jh

theoremₛ row (jh : M.mem j H) (c₀ : Cell_d D j w A) : TipCell_d j w A :=
  ctx.table.2 _ jh _ _ c₀

theoremₛ leg (jh : M.mem j H) (c₀ : Cell_d D j w A) :
    Rd_entry_d i f A ↔ M.mem i j ∧ TipLeg_d i j f := (ctx.row jh c₀).2.2 _ _

theoremₛ pick (jh : M.mem j H) (c₀ : Cell_d D j w A) (ij : M.mem i j)
    (it : Le_d i t) (tj : Le_d t j) : ∃ f, Rd_entry_d i f A ∧ Tip_d i t f := by
  obtain ⟨f,d⟩ := tip Z ctx.ord (ctx.ord.transitive _ jh _ ij) (tj.inside ctx.ord jh)
  exact ⟨f,(ctx.leg jh c₀).mpr ⟨ij,t,it,tj,d⟩,d⟩

end TipRows

end InfinitaryCombinatorics.Jensen.MorassTwo

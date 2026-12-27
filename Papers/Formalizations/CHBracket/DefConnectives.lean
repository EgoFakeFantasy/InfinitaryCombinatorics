import Formalizations.CHBracket.DefRelation

/-!
# Boolean operations, projections and definable functions

A definable function into the source is specified by a formula for
its graph. The argument list may be pulled back by any finite map.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower
variable {W : World} {n m : ℕ}

namespace DefRel
variable {P Q : Vars W n → Prop}

theorem either (a : DefRel W P) (b : DefRel W Q) :
    DefRel W (fun ρ => P ρ ∨ Q ρ) :=
  (a.neg.both b.neg).neg.congr fun _ => by tauto

theorem imp (a : DefRel W P) (b : DefRel W Q) :
    DefRel W (fun ρ => P ρ → Q ρ) :=
  (a.both b.neg).neg.congr fun _ => by tauto

theorem iffE (a : DefRel W P) (b : DefRel W Q) :
    DefRel W (fun ρ => P ρ ↔ Q ρ) :=
  ((a.imp b).both (b.imp a)).congr fun _ => iff_iff_implies_and_implies.symm

theorem all {R : Vars W (n+1) → Prop} (h : DefRel W R) :
    DefRel W (fun ρ => ∀ x, R (Fin.cons x ρ)) :=
  h.neg.existsE.neg.congr fun _ => by simp

theorem mem (i j : Fin n) : DefRel W (fun ρ => (ρ i).val ∈ (ρ j).val) :=
  ⟨2,.mem 0 1,![.inl i,.inl j],fun _ => Iff.rfl⟩

theorem eq (i j : Fin n) : DefRel W (fun ρ => ρ i = ρ j) :=
  ⟨2,.eq 0 1,![.inl i,.inl j],fun _ => Subtype.val_inj⟩

theorem constEq (i : Fin n) (x : Val W) : DefRel W (fun ρ => ρ i = x) :=
  ⟨2,.eq 0 1,![.inl i,.inr x],fun _ => Subtype.val_inj⟩

theorem belongs (i : Fin n) (x : Val W) : DefRel W (fun ρ => (ρ i).val ∈ x.val) :=
  ⟨2,.mem 0 1,![.inl i,.inr x],fun _ => Iff.rfl⟩

theorem edge (i j : Fin n) (x : Val W) : DefRel W (fun ρ => (ρ i).val.pair (ρ j).val ∈ x.val) :=
  ⟨3,.edge 2 0 1,![.inl i,.inl j,.inr x],fun _ => Iff.rfl⟩

theorem trivial : DefRel W (fun _ : Vars W n => True) :=
  ((eq (W := W) (n := n+1) 0 0).all).congr fun _ => by simp

end DefRel

def DefFun (W : World) {n : ℕ} (f : Vars W n → Val W) : Prop :=
  DefRel W (fun ρ : Vars W (n+1) => ρ 0 = f (Fin.tail ρ))

namespace DefFun
variable {f g : Vars W n → Val W}

theorem var (i : Fin n) : DefFun W (fun ρ => ρ i) := DefRel.eq 0 i.succ

theorem const (x : Val W) : DefFun W (fun _ : Vars W n => x) :=
  DefRel.constEq (n := n+1) 0 x

theorem pull (a : DefFun W f) (σ : Fin n → Fin m) : DefFun W (fun ρ => f (ρ ∘ σ)) := by
  let τ : Fin (n+1) → Fin (m+1) := Fin.cons 0 fun i => (σ i).succ
  exact DefRel.pull a τ

theorem apply {P : Vars W (n+1) → Prop} (a : DefFun W f) (p : DefRel W P) :
    DefRel W (fun ρ => P (Fin.cons (f ρ) ρ)) := by
  apply (DefRel.both a p).existsE.congr
  intro ρ
  simp only [Fin.cons_zero,Fin.tail_cons,exists_eq_left]

theorem mem (a : DefFun W f) (b : DefFun W g) :
    DefRel W (fun ρ => (f ρ).val ∈ (g ρ).val) :=
  b.apply ((a.pull Fin.succ).apply (DefRel.mem 0 1))

theorem eq (a : DefFun W f) (b : DefFun W g) :
    DefRel W (fun ρ => f ρ = g ρ) :=
  b.apply ((a.pull Fin.succ).apply (DefRel.eq 0 1))

theorem subset (a : DefFun W f) (b : DefFun W g) :
    DefRel W (fun ρ => ∀ y : Val W, y.val ∈ (f ρ).val → y.val ∈ (g ρ).val) :=
  (((var 0).mem (a.pull Fin.succ)).imp ((var 0).mem (b.pull Fin.succ))).all

end DefFun

end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

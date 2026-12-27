import Formalizations.CHBracket.ReturnFilter

/-!
# First-order definability with parameters

A finite list of arguments to a test consists of variables and
parameters from a fixed transitive model. Combining formulas uses
disjoint copies of the two lists. This lets us treat parameter
assignments that are given on all free variables.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower

abbrev Val (W : World) := ↥W.U
abbrev Vars (W : World) (n : ℕ) := Fin n → Val W
abbrev Slot (W : World) (n : ℕ) := Fin n ⊕ Val W

variable {W : World} {n m : ℕ}

def read (ρ : Vars W n) (x : Slot W n) : Z := (Sum.elim ρ id x).val

def DefRel (W : World) {n : ℕ} (P : Vars W n → Prop) : Prop :=
  ∃ k, ∃ p : Test k, ∃ v : Fin k → Slot W n, ∀ ρ, p.eval W (read ρ ∘ v) ↔ P ρ

namespace DefRel
variable {P Q : Vars W n → Prop}

theorem congr (h : DefRel W P) (t : ∀ ρ, P ρ ↔ Q ρ) : DefRel W Q :=
  (show P = Q from funext fun ρ => propext (t ρ)) ▸ h

theorem neg (h : DefRel W P) : DefRel W (fun ρ => ¬ P ρ) := by
  obtain ⟨k,p,v,e⟩ := h
  exact ⟨k,p.neg,v,fun ρ => not_congr (e ρ)⟩

theorem both (h : DefRel W P) (a : DefRel W Q) : DefRel W (fun ρ => P ρ ∧ Q ρ) := by
  obtain ⟨k,p,v,e⟩ := h
  obtain ⟨l,q,w,d⟩ := a
  refine ⟨k+l,.both (p.sub (Fin.castAdd l)) (q.sub (Fin.natAdd k)),Fin.append v w,fun ρ => ?_⟩
  have left : (read ρ ∘ Fin.append v w) ∘ Fin.castAdd l = read ρ ∘ v := by
    funext i
    simp only [Function.comp_apply,Fin.append_left]
  have right : (read ρ ∘ Fin.append v w) ∘ Fin.natAdd k = read ρ ∘ w := by
    funext i
    simp only [Function.comp_apply,Fin.append_right]
  change (p.eval W ((read ρ ∘ Fin.append v w) ∘ Fin.castAdd l) ∧
    q.eval W ((read ρ ∘ Fin.append v w) ∘ Fin.natAdd k)) ↔ _
  rw [left,right,e,d]

theorem pull (h : DefRel W P) (σ : Fin n → Fin m) : DefRel W (fun ρ => P (ρ ∘ σ)) := by
  obtain ⟨k,p,v,e⟩ := h
  refine ⟨k,p,Sum.map σ id ∘ v,fun ρ => ?_⟩
  have eq : read ρ ∘ (Sum.map σ id ∘ v) = read (ρ ∘ σ) ∘ v := by
    funext i
    simp only [Function.comp_apply]
    cases v i <;> rfl
  rw [eq,e]

def drop (W : World) {n : ℕ} : Slot W (n+1) → Slot W n
  | .inr x => .inr x
  | .inl i => Fin.cases (.inr W.inhabited.some) Sum.inl i

def select {k : ℕ} (i : Fin k) : Slot W (n+1) → Fin (k+1)
  | .inr _ => i.succ
  | .inl j => Fin.cases 0 (fun _ => i.succ) j

theorem existsE {R : Vars W (n+1) → Prop} (h : DefRel W R) :
    DefRel W (fun ρ => ∃ x, R (Fin.cons x ρ)) := by
  obtain ⟨k,p,v,e⟩ := h
  let σ := fun i => select i (v i)
  refine ⟨k,.ex (p.sub σ),drop W ∘ v,fun ρ => ?_⟩
  have shift (x : Val W) :
      Fin.cons x.val (read ρ ∘ (drop W ∘ v)) ∘ σ = read (Fin.cons x ρ) ∘ v := by
    funext i
    change (Fin.cons x.val (read ρ ∘ (drop W ∘ v)) : Fin (k+1) → Z) (select i (v i)) = read (Fin.cons x ρ) (v i)
    cases t : v i with
    | inl j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        change read ρ (drop W (v i)) = _
        rw [t]
        rfl
    | inr z =>
      change read ρ (drop W (v i)) = _
      rw [t]
      rfl
  change (∃ x ∈ W.U, p.eval W (Fin.cons x (read ρ ∘ (drop W ∘ v)) ∘ σ)) ↔ _
  constructor
  · rintro ⟨x,a,t⟩
    have q := shift ⟨x,a⟩
    exact ⟨⟨x,a⟩,(e _).mp ((congrArg (p.eval W) q).mp t)⟩
  rintro ⟨x,t⟩
  exact ⟨_,x.property,(congrArg (p.eval W) (shift x)).mpr ((e _).mpr t)⟩

end DefRel
end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

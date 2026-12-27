import Formalizations.CHBracket.WorldPair

/-!
# Separation and its elementary image

Commutation is proved for the formula with the full list of parameters.
In the target universe it can be evaluated at points outside the range
of the embedding.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {n : ℕ} {W V : World} {A B : Z}

namespace Test

def exIn (i : Fin n) (p : Test (n+1)) : Test n :=
  (ex (both (mem 0 i.succ) p)).read
    (fun W ρ => ∃ x ∈ ρ i, p.eval W (Fin.cons x ρ)) (by
      intro W ρ h
      exact ⟨fun ⟨x,_,m,t⟩ => ⟨x,m,t⟩,fun ⟨x,m,t⟩ => ⟨x,World.down (h i) m,m,t⟩⟩)

def allIn (i : Fin n) (p : Test (n+1)) : Test n :=
  (all (thenP (mem 0 i.succ) p)).read
    (fun W ρ => ∀ x ∈ ρ i, p.eval W (Fin.cons x ρ)) (by
      intro W ρ h
      exact ⟨fun g x m => g x (World.down (h i) m) m,fun g x _ m => g x m⟩)

def specifies (p : Test (n+1)) : Test (n+2) :=
  all (equiv (mem 0 1) (both (mem 0 2)
    (p.sub (Fin.cons 0 (fun i => i.succ.succ.succ)))))

theorem specifies_iff (p : Test (n+1)) (ρ : Fin n → Z) (h : B ∈ W.U) (a : A ∈ W.U) :
    (p.specifies.eval W (Fin.cons B (Fin.cons A ρ))) ↔
      ∀ x, x ∈ B ↔ x ∈ A ∧ p.eval W (Fin.cons x ρ) := by
  have shift (x : Z) :
      (Fin.cons x (Fin.cons B (Fin.cons A ρ))) ∘
        (Fin.cons (0 : Fin (n+3)) (fun i : Fin n => i.succ.succ.succ)) = Fin.cons x ρ := by
    funext i
    cases i using Fin.cases <;> rfl
  change (∀ x ∈ W.U, x ∈ B ↔ x ∈ A ∧
    p.eval W ((Fin.cons x (Fin.cons B (Fin.cons A ρ))) ∘ _)) ↔ _
  simp only [shift]
  constructor
  · intro q x
    by_cases hx : x ∈ W.U
    · exact q x hx
    exact iff_of_false (fun m => hx (World.down h m)) (fun m => hx (World.down a m.1))
  exact fun q x _ => q x

end Test

theorem World.cut (a : A ∈ W.U) (p : Test (n+1)) (ρ : Fin n → Z)
    (h : ∀ i, ρ i ∈ W.U)
    (eq : ∀ x, x ∈ B ↔ x ∈ A ∧ p.eval W (Fin.cons x ρ)) : B ∈ W.U := by
  have e : B = ZFSet.sep (fun x => p.eval W (Fin.cons x ρ)) A :=
    ZFSet.ext fun x => by rw [eq,ZFSet.mem_sep]
  exact e.symm ▸ World.separate a p ρ h

theorem Elementary.image (e : Elementary W V) (p : Test (n+1)) (ρ : Fin n → Z)
    (h : ∀ i, ρ i ∈ W.U) (a : A ∈ W.U) (b : B ∈ W.U)
    (eq : ∀ x, x ∈ B ↔ x ∈ A ∧ p.eval W (Fin.cons x ρ)) :
    ∀ x, x ∈ e.j B ↔ x ∈ e.j A ∧ p.eval V (Fin.cons x (e.j ∘ ρ)) := by
  have hy : ∀ i, (Fin.cons B (Fin.cons A ρ) : Fin (n+2) → Z) i ∈ W.U := by
    intro i
    cases i using Fin.cases with
    | zero => exact b
    | succ i =>
      cases i using Fin.cases with
      | zero => exact a
      | succ j => exact h j
  have u := (e.iff p.specifies _ hy).mp ((p.specifies_iff _ b a).mpr eq)
  have r : e.j ∘ Fin.cons B (Fin.cons A ρ) =
      Fin.cons (e.j B) (Fin.cons (e.j A) (e.j ∘ ρ)) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [r] at u
  exact (p.specifies_iff _ (e.maps b) (e.maps a)).mp u

theorem Elementary.member (e : Elementary W V) (a : A ∈ W.U) (b : B ∈ W.U) :
    A ∈ B ↔ e.j A ∈ e.j B :=
  e.iff (.mem 0 1) ![A,B] (by intro i; fin_cases i <;> [exact a;exact b])

theorem Elementary.edge (e : Elementary W V) {C : Z} (a : A ∈ W.U) (b : B ∈ W.U)
    (c : C ∈ W.U) : A.pair B ∈ C ↔ (e.j A).pair (e.j B) ∈ e.j C :=
  e.iff (.edge 2 0 1) ![A,B,C] (by intro i; fin_cases i <;> [exact a;exact b;exact c])

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

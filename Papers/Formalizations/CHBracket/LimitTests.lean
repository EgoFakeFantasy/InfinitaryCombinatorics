import Formalizations.CHBracket.TableSelection
import Formalizations.CHBracket.SeedCalculation

/-!
# Evaluating two-variable tests at the critical index

Parameters are arbitrary finite lists. The first argument is a value
of an internal sequence. The second is its index.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

variable {n : ℕ}

def Test.atTwo (p : Test (n+2)) (W : World) (v : Fin n → Z) (x i : Z) : Prop :=
  p.eval W (Fin.cons x (Fin.cons i v))

theorem mapTwo (j : Z → Z) (x i : Z) (v : Fin n → Z) :
    j ∘ Fin.cons x (Fin.cons i v) = Fin.cons (j x) (Fin.cons (j i) (j ∘ v)) := by
  funext k
  cases k using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases <;> rfl

theorem Elementary.atTwo {W V : World} (e : Elementary W V)
    (p : Test (n+2)) (v : Fin n → Z) (m : ∀ i, v i ∈ W.U)
    {x i : Z} (a : x ∈ W.U) (b : i ∈ W.U) :
    p.atTwo W v x i ↔ p.atTwo V (e.j ∘ v) (e.j x) (e.j i) := by
  have t : ∀ j, (Fin.cons x (Fin.cons i v) : Fin (n+2) → Z) j ∈ W.U := by
    intro j
    cases j using Fin.cases with
    | zero => exact a
    | succ j =>
      cases j using Fin.cases with
      | zero => exact b
      | succ j => exact m j
  have h := e.iff p _ t
  rw [mapTwo] at h
  exact h

namespace InternalPower.Source
variable (S : Source κ)

theorem limit_test (p : Test (n+2)) (v : Fin n → Z) (m : ∀ i, v i ∈ S.W.U)
    (a : S.T) :
    p.atTwo S.world (S.j ∘ v) (S.collapse a) (K κ) ↔
      ∀ᶠ i in S.U, p.atTwo S.W v (a.f i).val (idx i) := by
  let f : Fin (n+2) → S.T := Fin.cons a (Fin.cons S.diag (fun i => S.const ⟨v i,m i⟩))
  have ft : (fun t => S.collapse (f t)) =
      Fin.cons (S.collapse a) (Fin.cons (K κ) (S.j ∘ v)) := by
    funext t
    cases t using Fin.cases with
    | zero => rfl
    | succ t =>
      cases t using Fin.cases with
      | zero => exact S.diagonal
      | succ i => exact (S.j_val ⟨v i,m i⟩).symm
  have fs (i : Stage κ) : (fun t => ((f t).f i).val) =
      Fin.cons (a.f i).val (Fin.cons (idx i) v) := by
    funext t
    cases t using Fin.cases with
    | zero => rfl
    | succ t => cases t using Fin.cases <;> rfl
  have l := S.test_los p f
  simp only [ft,fs] at l
  constructor
  · exact fun h => l.mono fun _ u => u.mp h
  intro h
  obtain ⟨_,b,c⟩ := (l.and h).exists
  exact b.mpr c

theorem double_test (g : S.Listed) (p : Test (n+2)) (v : Fin n → Z)
    (m : ∀ i, v i ∈ S.world.U) (a : S.T)
    (s : ∀ i, S.W.SmallObject (K κ) (a.f i).val) :
    p.atTwo (S.second g).world ((S.sigmaMap g).j ∘ v) (S.collapse a) (K κ) ↔
      ∀ᶠ i in S.U, p.atTwo S.world v (a.f i).val (idx i) := by
  have h := (S.second g).limit_test p v m (S.left a)
  have f : (S.second g).collapse (S.left a) = S.collapse a :=
    (S.factor_at g a).symm.trans (S.factor_small g (S.small_limit a (Eventually.of_forall s)))
  rw [f] at h
  refine h.trans (eventually_congr (Eventually.of_forall fun i => ?_))
  change p.atTwo S.world v (S.j (a.f i).val) (idx i) ↔ _
  rw [S.fix_small (s i)]

end InternalPower.Source
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

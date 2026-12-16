import InfinitaryCombinatorics.PCF.MarginPairs

/-!
# Literal pushback to the original finite-exception ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

variable {y : ℕ → Point δ}

theorem MarginPairs.increasing (p : MarginPairs T P i f e y) : StrictMono e :=
  strictMono_nat_of_lt_succ fun m => (p.upper m).trans (p.lower (m+1))

theorem MarginPairs.pull (p : MarginPairs T P i f e y) :
    ∃ q : Point δ → Point δ, (∀ m, q (e m) = y m) ∧
      ((Ideal.finiteSet ℕ).pushforward f).Le
        (((Ideal.finiteSet ℕ).pushforward e).pushforward q) ∧
      ∀ n, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => P n j (q j) := by
  let q := y ∘ Function.invFun e
  have hq (m) : q (e m) = y m := by
    simp only [q,Function.comp,Function.leftInverse_invFun p.increasing.injective m]
  refine ⟨q,hq,?_,?_⟩
  · have hs : StrictMono y :=
      strictMono_nat_of_lt_succ fun m => (p.lower m).trans (p.upper m)
    intro A hA
    change {m | A (f m)}.Finite at hA
    change {m | A (q (e m))}.Finite
    refine ((hA.image f).preimage hs.injective.injOn).subset ?_
    intro m hm
    change A (q (e m)) at hm
    rw [hq] at hm
    obtain ⟨l,hl⟩ := p.original m
    exact ⟨l,show A (f l) from hl.symm ▸ hm,hl⟩
  intro n
  change {m | ¬ P n (e m) (q (e m))}.Finite
  apply (finite_lt_nat n).subset
  intro m hm
  exact lt_of_not_ge fun h => hm ((hq m).symm ▸ p.hit m n h)

theorem MarginPairs.tails (p : MarginPairs T P i f e y)
    (hf : ∀ l < i, ((Ideal.finiteSet ℕ).pushforward f).Eventually fun j => l < j) :
    ∀ l < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => l < j := by
  obtain ⟨q,hq,hp,_⟩ := p.pull
  intro l hl
  have h : (Ideal.finiteSet ℕ).Eventually fun m => l < q (e m) := hp _ (hf l hl)
  exact (Ideal.finiteSet ℕ).eventually_mono h fun m hm =>
    (hm.trans_eq (hq m)).trans (p.lower m)

end InfinitaryCombinatorics.PCF

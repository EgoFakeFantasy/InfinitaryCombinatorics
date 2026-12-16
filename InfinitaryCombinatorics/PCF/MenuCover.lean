import InfinitaryCombinatorics.PCF.OwnerAllSpectra

/-!
# All first-block hats lie in a single finite cover
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A : Type u} {χ τ ν : Cardinal.{u}} {u₀ : A → Cardinal.{u}}
  {B : Cardinal.{u} → Set A} {d : ℕ → A} {r : ℕ → ℕ} {M : ℕ → Set A}
  {S : Set ℕ} {P Q : Set A} {N n m : ℕ} {U : Ideal A}

def MenuHats (χ : Cardinal.{u}) (B : Cardinal.{u} → Set A) (N : ℕ) : Set A :=
  {x | x ∈ B (Order.succ (omegaStep χ)) ∨ ∃ q < N, x ∈ B (finStep χ (q+1))}

def CoversFloor (χ : Cardinal.{u}) (B : Cardinal.{u} → Set A) (N : ℕ) : Prop :=
  ∀ n, B (finStep χ (n+1)) ⊆ MenuHats χ B N

theorem FloorMatrix.cover (w : FloorMatrix χ u₀ B d) : ∃ N, CoversFloor χ B N := by
  obtain ⟨ρ,hρ,h⟩ := (w.system.generates _).tail_of_minimal_pp
    (omegaStep_singular w.singular.aleph0_le) w.regular w.prog w.vertical
  obtain ⟨N,hN⟩ := below_omegaStep hρ
  refine ⟨N,fun n x hx => ?_⟩
  by_cases hlt : n < N
  · exact Or.inr ⟨n,hlt,hx⟩
  have hm : d n ∈ B (Order.succ (omegaStep χ)) := by
    apply h
    · rw [w.mark]
      exact hN.trans_le ((finStep_strictMono _).monotone (by omega))
    rw [w.mark]
    exact finStep_lt_omegaStep _ _
  left
  apply w.system.transitive _ _ hm
  rw [w.mark]
  exact hx

theorem FloorMatrix.prior (w : FloorMatrix χ u₀ B d)
    (hp : U.IsProper) (ht : HasTrueCofinality (frame u₀ U) (length τ))
    (n : ℕ) (hn : ∀ q < n, finStep χ (q+1) < τ) :
    U.Eventually fun x => ∀ q < n, x ∉ B (finStep χ (q+1)) := by
  have hw := (w.system.readout_iff w.regular w.prog w.prog hp id).mp ht
  induction n with
  | zero => exact U.eventually_of_forall fun _ q hq => (Nat.not_lt_zero q hq).elim
  | succ m ih =>
    have hl := hw.2 _ (hn m (Nat.lt_succ_self _))
    apply U.eventually_mono (U.eventually_and (ih (fun q hq => hn q (by omega))) hl)
    rintro x h q hq
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with h'|rfl
    · exact h.1 q h'
    exact h.2

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.PacketLawTransfer

/-!
# Excluding packet targets at different heights

The source is at row n and the recipient at row s ≥ n. We use pp
only at named blocks; the terminal value need only miss the named
block ends in the particular finite run under consideration.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

theorem HeightTrap.skew_exclusion
    (h : HeightTrap (rowArray k) (fun i n => (i,n+1)) U B τ)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : τ.IsRegular) (i : Point δ) (a : ℕ)
    (hmiss : ∀ b < a, ∀ t, omegaStep (k t) = omegaStep (omegaStep^[b] (k i)) →
      Order.succ (omegaStep (k t)) ≠ τ) :
    U.Eventually fun j => ∃ d : ℕ, ∀ n ≥ d, ∀ s ≥ n, ∀ t, k i ≤ k t →
      finStep (k t) (s+1) ≤ τ → (j,n+1) ∈ B (finStep (k t) (s+1)) →
      omegaStep^[a] (k i) ≤ k t := by
  induction a with
  | zero => exact U.eventually_of_forall fun _ => ⟨0,fun _ _ _ _ _ ht _ _ => ht⟩
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    let α := omegaStep^[a] (k i)
    have hα := (hk i).trans (le_iterate_omegaStep (k i) a)
    have prev := ih fun b hb => hmiss b (Nat.lt_succ_of_lt hb)
    have hexcluded : U.Eventually fun j => ∃ d : ℕ, ∀ n ≥ d, ∀ s ≥ n, ∀ t,
        finStep (k t) (s+1) ≤ τ → (j,n+1) ∈ B (finStep (k t) (s+1)) →
        omegaStep (k t) ≠ omegaStep α := by
      by_cases hx : ∃ x, omegaStep (k x) = omegaStep α
      · obtain ⟨x,hx⟩ := hx
        rw [← hx]
        have hs := omegaStep_singular (hk x)
        rcases lt_or_gt_of_ne (hmiss a (Nat.lt_succ_self _) x hx) with hlt|hlt
        · obtain ⟨ξ,hξ,he⟩ := (h.generates.generates _).tail_of_minimal_pp
            hs h.regular h.prog (hw x)
          obtain ⟨m,hm⟩ := uniform_finStep_cross ξ
          apply U.eventually_mono (h.avoid _ hlt)
          rintro j ⟨d,hd⟩
          refine ⟨max m d,fun n hn s hsn t _ hmem ht => ?_⟩
          have high : (t,s+1) ∈ B (Order.succ (omegaStep (k x))) := he (t,s+1)
            (hm s (((le_max_left _ _).trans hn).trans hsn) _ (hξ.trans_eq ht.symm))
            ((finStep_lt_omegaStep _ _).trans_eq ht)
          exact hd n ((le_max_right _ _).trans hn) (h.generates.transitive _ _ high hmem)
        have low : τ < omegaStep (k x) :=
          lt_of_le_of_ne (Order.lt_succ_iff.mp hlt) fun he => hs.not_isRegular (he ▸ hr)
        obtain ⟨m,hm⟩ := uniform_finStep_cross τ
        exact U.eventually_of_forall fun _ =>
          ⟨m,fun _ hn s hsn _ ht _ he =>
            ht.not_gt (hm s (hn.trans hsn) _ (low.trans_eq he.symm))⟩
      exact U.eventually_of_forall fun _ => ⟨0,fun _ _ _ _ t _ _ he => hx ⟨t,he⟩⟩
    apply U.eventually_mono (U.eventually_and prev hexcluded)
    rintro j ⟨⟨d,hd⟩,⟨r,hh⟩⟩
    refine ⟨max d r,fun n hn s hsn t ht hv hb => le_of_not_gt fun hlt => ?_⟩
    have hbase : α ≤ k t := hd n ((le_max_left _ _).trans hn) s hsn t ht hv hb
    exact hh n ((le_max_right _ _).trans hn) s hsn t hv hb
      (le_antisymm (omegaStep_le hlt (omegaStep_singular hα)) (omegaStep_monotone hbase))

end InfinitaryCombinatorics.PCF

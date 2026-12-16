import InfinitaryCombinatorics.PCF.FloorVisit

/-!
# Test all possible lower labels, without assuming an ultrafilter
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ χ τ ν : Cardinal.{u}} {I A : Type u} {K : Ideal I}
  {u₀ : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : ℕ → A}
  {p p' : I → A} {r : I → ℕ} {n m : ℕ}

theorem FloorVisit.reject_below (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) (hν : ν < Order.succ (omegaStep χ))
    (he : ∀ q, ν = finStep χ (q+1) → K.Eventually fun x => q < r x) :
    K.Eventually fun x => p x ∉ B ν := by
  by_cases hx : Possible u₀ ν
  · have hr := hx.1
    have hl := (Order.lt_succ_iff.mp hν).lt_of_ne
      (fun h => (omegaStep_singular w.singular.aleph0_le).not_isRegular (h ▸ hr))
    rcases lt_trichotomy ν χ with hv|hv|hv
    · exact v.reject_low w hv
    · exact (w.singular.not_isRegular (hv ▸ hr)).elim
    obtain ⟨l,hl⟩ := below_omegaStep hl
    obtain ⟨q,hq⟩ := mem_finStep_interval hv hl.le
    apply K.eventually_mono (K.eventually_and v.pass (he q.val hq))
    intro x h
    rw [hq]
    exact h.1.2 q.val h.2
  rw [w.system.empty _ hx]
  exact K.eventually_of_forall fun _ h => h

theorem FloorVisit.min_floor (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) (ht : HasTrueCofinality (frame (u₀ ∘ p) K) (length τ))
    (n : ℕ) (hn : ∀ q < n, finStep χ (q+1) < τ) :
    K.Eventually fun x => n ≤ r x := by
  have hw := (w.system.readout_iff w.regular w.prog v.small v.proper p).mp ht
  induction n with
  | zero => exact K.eventually_of_forall fun _ => Nat.zero_le _
  | succ m ih =>
    have hl := hw.2 _ (hn m (Nat.lt_succ_self _))
    have hi := ih (fun q h => hn q (Nat.lt_succ_of_lt h))
    apply K.eventually_mono (K.eventually_and hi (K.eventually_and hl v.pass))
    rintro x ⟨hx,hy,hz⟩
    exact Nat.succ_le_of_lt (hx.lt_of_ne fun he => hy (he.symm ▸ hz.1))

end InfinitaryCombinatorics.PCF

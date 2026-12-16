import InfinitaryCombinatorics.PCF.MenuCover

/-!
# A height bound and the finite orthogonal packet
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A : Type u} {χ τ ν : Cardinal.{u}} {u₀ : A → Cardinal.{u}}
  {B : Cardinal.{u} → Set A} {d : ℕ → A} {r : ℕ → ℕ} {M : ℕ → Set A}
  {S : Set ℕ} {P Q : Set A} {N n m : ℕ} {U : Ideal A}

theorem FloorMatrix.cover_away (w : FloorMatrix χ u₀ B d)
    (hp : U.IsProper) (ht : HasTrueCofinality (frame u₀ U) (length τ))
    (hτ : Order.succ (omegaStep χ) < τ) (N : ℕ) :
    U.Eventually fun x => x ∉ MenuHats χ B N := by
  have hw := (w.system.readout_iff w.regular w.prog w.prog hp id).mp ht
  have h := w.prior hp ht N fun _ _ =>
    (finStep_lt_omegaStep _ _).trans ((Order.lt_succ _).trans hτ)
  apply U.eventually_mono (U.eventually_and (hw.2 _ hτ) h)
  rintro x hx (hs|⟨n,hn,hh⟩)
  · exact hx.1 hs
  exact hx.2 n hn hh

theorem FloorMatrix.cover_bound (w : FloorMatrix χ u₀ B d)
    (hP : P ⊆ MenuHats χ B N) (ht : OnSupport u₀ P τ) :
    τ ≤ Order.succ (omegaStep χ) := by
  obtain ⟨U,hu,hh,ht⟩ := ht
  have hp : U.Eventually P := Classical.byContradiction fun h =>
    hh ((hu.small_iff_not_eventually _).mpr h)
  by_contra! h
  exact hu.1.not_eventually_of_forall_not (fun x hx => hx.2 (hP hx.1))
    (U.eventually_and hp (w.cover_away hu.1 ht h N))

theorem FloorMatrix.first_case (w : FloorMatrix χ u₀ B d)
    (ht : OnSupport u₀ P τ) (hl : χ < τ) (hh : τ < Order.succ (omegaStep χ)) :
    ∃ n, τ = finStep χ (n+1) := by
  obtain ⟨U,hu,_,he⟩ := ht
  have hr := true_length_regular w.regular hu.1 he
  have hv := (Order.lt_succ_iff.mp hh).lt_of_ne
    (fun h => (omegaStep_singular w.singular.aleph0_le).not_isRegular (h ▸ hr))
  obtain ⟨m,hm⟩ := below_omegaStep hv
  obtain ⟨n,hn⟩ := mem_finStep_interval hl hm.le
  exact ⟨n.val,hn⟩

end InfinitaryCombinatorics.PCF

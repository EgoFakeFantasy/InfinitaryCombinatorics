import InfinitaryCombinatorics.PCF.FloorRange

/-!
# Sufficiency for both phases of a first-block height law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ χ τ ν : Cardinal.{u}} {I A : Type u} {K : Ideal I}
  {u₀ : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : ℕ → A}
  {p p' : I → A} {r : I → ℕ} {n m : ℕ}

theorem FloorVisit.actual_fixed (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) (he : K.Eventually fun x => r x = n) :
    HasTrueCofinality (frame (u₀ ∘ p) K) (length (finStep χ (n+1))) := by
  apply (w.system.readout_iff w.regular w.prog v.small v.proper p).mpr
  refine ⟨K.eventually_mono (K.eventually_and he v.pass) (fun _ h => h.1 ▸ h.2.1), ?_⟩
  intro ν hν
  refine v.reject_below w ((hν.trans (finStep_lt_omegaStep _ _)).trans
    (Order.lt_succ _)) ?_
  rintro q rfl
  have hq := Nat.lt_of_succ_lt_succ ((finStep_strictMono χ).lt_iff_lt.mp hν)
  exact K.eventually_mono he fun _ hx => hq.trans_eq hx.symm

theorem FloorVisit.actual_divergent (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) (hg : HeightDiverges K r) :
    HasTrueCofinality (frame (u₀ ∘ p) K) (length (Order.succ (omegaStep χ))) := by
  exact (w.system.readout_iff w.regular w.prog v.small v.proper p).mpr
    ⟨v.enters_terminal w hg, fun _ hν => v.reject_below w hν (fun q _ => hg q)⟩

end InfinitaryCombinatorics.PCF

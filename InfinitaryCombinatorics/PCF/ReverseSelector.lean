import InfinitaryCombinatorics.PCF.ReversalCell

/-!
# One earlier source coordinate for every eligible height at a station
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}
theorem LateCutKernel.selector (v : LateCutKernel k E T a W) (w : CutLaw T i U)
    (hi : Order.cof (Iio i) = ℵ₀) (P₀ : ℕ → Point δ → Point δ → Prop)
    (hp : ∀ m, U.Eventually fun j => (W j).Eventually fun l => P₀ m l j) :
    ∃ B : Point δ → ℕ, HeightDiverges U B ∧ ∃ z : Point δ → Point δ,
      (∀ t < i, U.Eventually fun j => t < z j) ∧ U.Eventually fun j =>
        z j ∈ E ∧ z j < j ∧ ∀ m < B j, P₀ m (z j) j := by
  classical
  obtain ⟨e,he,hc⟩ := site_sequence hi
  let A (m : ℕ) (j : Point δ) := (W j).Eventually fun l => P₀ m l j ∧ e m < l
  have ha (m : ℕ) : U.Eventually (A m) := by
    apply U.eventually_mono (U.eventually_and (hp m) (U.eventually_and w.sites
      (w.finalSeg _ (he m))))
    exact fun j hj => (W j).eventually_and hj.1 ((v.actual j hj.2.1.1).1.finalSeg _ hj.2.2)
  obtain ⟨B,hB,hB'⟩ := w.packet_budget hi A ha
  have aux (j) (hj : j ∈ T ∧ ∀ m < B j, A m j) :
      ∃ l, l ∈ E ∧ l < j ∧ ∀ m < B j, P₀ m l j ∧ e m < l := by
    have hm (q : ℕ) (hq : q ≤ B j) : (W j).Eventually fun l =>
        ∀ m < q, P₀ m l j ∧ e m < l := by
      induction q with
      | zero => exact (W j).eventually_of_forall fun _ n hn => (Nat.not_lt_zero n hn).elim
      | succ q ih =>
        apply (W j).eventually_mono ((W j).eventually_and (ih (Nat.le_of_succ_le hq)) (hj.2 q hq))
        intro l hl m h
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h'|rfl
        · exact hl.1 m h'
        exact hl.2
    by_contra hn
    exact (v.ultra j).1.not_eventually_of_forall_not (fun l hl => hn ⟨l,hl.1.1,hl.1.2,hl.2⟩)
      ((W j).eventually_and (v.actual j hj.1).1.sites (hm _ le_rfl))
  letI : Nonempty (Point δ) := ⟨i⟩
  choose! z hz using aux
  have hv := U.eventually_mono (U.eventually_and w.sites hB') (fun j hj => hz j ⟨hj.1.1,hj.2⟩)
  refine ⟨B,hB,z,?_,U.eventually_mono hv fun _ hj =>
    ⟨hj.1,hj.2.1,fun m hm => (hj.2.2 m hm).1⟩⟩
  intro t ht
  obtain ⟨m,hm⟩ := hc t ht
  exact U.eventually_mono (U.eventually_and hv (hB m)) fun _ hj =>
    hm.trans_lt (hj.1.2.2 m hj.2).2

end InfinitaryCombinatorics.PCF

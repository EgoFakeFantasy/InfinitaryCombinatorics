import InfinitaryCombinatorics.PCF.DoubleRejection

/-!
# A numerical strict ceiling test for moving original heights under proper laws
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
theorem CutRowData.double_bound (h : CutRowData k μ G C)
    (hs : (k i).IsSingular) (hA : #A ≤ δ) (hp : J'.IsProper)
    {y : A → ℕ} (hg : HeightDiverges J' y)
    (hl : ∀ ρ < k i, J'.Eventually fun x => ρ < rowArray k (p x))
    (hz : J'.Eventually fun x => DoubleRejection k G i (y x) (p x))
    (ht : HasTrueCofinality (frame (rowArray k ∘ p) J') (length τ)) :
    omegaStep (omegaStep (k i)) < τ := by
  have hw := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (h.array_small hA) hp p).mp ht
  have hr := true_length_regular (fun x => rowArray_regular h.aleph (p x)) hp ht
  have hχ : k i < τ := by
    rcases lt_trichotomy τ (k i) with h'|h'|h'
    · exact (hp.not_eventually_of_forall_not (fun _ hx =>
        hx.2.not_ge ((h.system.generates _).le (rowArray_regular h.aleph) hx.1))
        (J'.eventually_and hw.1 (hl _ h'))).elim
    · exact (hs.not_isRegular (h' ▸ hr)).elim
    exact h'
  have hm := omegaStep_singular hs.aleph0_le
  have hm' : omegaStep (k i) < τ := by
    rcases lt_trichotomy τ (omegaStep (k i)) with h'|h'|h'
    · obtain ⟨m,hmt⟩ := below_omegaStep h'
      obtain ⟨q,hq⟩ := mem_finStep_interval hχ hmt.le
      subst τ
      exact (hp.not_eventually_of_forall_not (fun _ hx => hx.2.1 ⟨q.val+1,hx.1⟩)
        (J'.eventually_and hw.1 hz)).elim
    · exact (hm.not_isRegular (h' ▸ hr)).elim
    exact h'
  rcases lt_trichotomy τ (omegaStep (omegaStep (k i))) with h'|h'|h'
  · obtain ⟨m,hmt⟩ := below_omegaStep h'
    obtain ⟨q,hq⟩ := mem_finStep_interval hm' hmt.le
    subst τ
    exact (hp.not_eventually_of_forall_not (fun _ hx => hx.2.1.2 q.val hx.2.2 hx.1)
      (J'.eventually_and hw.1 (J'.eventually_and hz (hg q.val)))).elim
  · exact ((omegaStep_singular hm.aleph0_le).not_isRegular (h' ▸ hr)).elim
  exact h'

end InfinitaryCombinatorics.PCF

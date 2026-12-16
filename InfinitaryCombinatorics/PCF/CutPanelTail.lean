import InfinitaryCombinatorics.PCF.CutHatContact

/-!
# Finite tests at one cut with an actual source restriction
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {H : Point δ → ℕ → Point δ → Prop}
  {R : Set (Point δ)} {l : Point δ} {s : Point δ → Point δ}
def cutPanel (E : Set (Point δ)) (H : Point δ → ℕ → Point δ → Prop)
    (a b : ℕ) (i : Point δ) : Set (Point δ) :=
  {j | j ∈ E ∧ j < i ∧ ∀ n ≥ a, n ≤ b → H i n j}

theorem cutPanel_mono (hab : a ≤ b) :
    cutPanel E H n b i ⊆ cutPanel E H n a i :=
  fun _ hj => ⟨hj.1,hj.2.1,fun _ hr hs => hj.2.2 _ hr (hs.trans hab)⟩

def panelSites (E : Set (Point δ)) (H : Point δ → ℕ → Point δ → Prop)
    (a b : ℕ) (T : Set (Point δ)) : Set (Point δ) :=
  {i | (∃ l, l < i) ∧ ∀ l < i, ∃ j ∈ T, j ∈ cutPanel E H a b i ∧ l < j}

theorem CutLaw.panel (w : CutLaw E i U)
    (h : ∀ n ≥ a, U.Eventually (H i n)) (b : ℕ) :
    U.Eventually (cutPanel E H a b i) := by
  induction b with
  | zero =>
    by_cases ha : a ≤ 0
    · refine U.eventually_mono (U.eventually_and w.sites (h 0 ha)) ?_
      intro j hj
      exact ⟨hj.1.1,hj.1.2,fun n _ hn => (Nat.eq_zero_of_le_zero hn).symm ▸ hj.2⟩
    exact U.eventually_mono w.sites fun _ hj =>
      ⟨hj.1,hj.2,fun _ hn hn' => (ha (hn.trans hn')).elim⟩
  | succ b ih =>
    by_cases ha : a ≤ b+1
    · refine U.eventually_mono (U.eventually_and ih (h _ ha)) ?_
      intro j hj
      refine ⟨hj.1.1,hj.1.2.1,?_⟩
      intro n hn hn'
      rcases hn'.eq_or_lt with rfl|hl
      · exact hj.2
      exact hj.1.2.2 n hn (Nat.le_of_lt_succ hl)
    exact U.eventually_mono w.sites fun _ hj =>
      ⟨hj.1,hj.2,fun _ hn hn' => (ha (hn.trans hn')).elim⟩

theorem CutLaw.panel_site (w : CutLaw E i U) (ht : U.Eventually T)
    (h : ∀ n ≥ a, U.Eventually (H i n)) (b : ℕ) : i ∈ panelSites E H a b T := by
  constructor
  · by_contra hn
    exact w.ultra.1.not_eventually_of_forall_not (fun j hj => hn ⟨j,hj.2⟩) w.sites
  intro l hl
  by_contra hn
  exact w.ultra.1.not_eventually_of_forall_not
    (fun j hj => hn ⟨j,hj.1,hj.2.1,hj.2.2⟩)
    (U.eventually_and ht (U.eventually_and (w.panel h b) (w.finalSeg _ hl)))

end InfinitaryCombinatorics.PCF

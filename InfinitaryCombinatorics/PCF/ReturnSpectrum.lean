import InfinitaryCombinatorics.PCF.ReturnedHeightFamily

/-!
# Recover the terminal value by genuine decoded graphs on every screen cone
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
  {G₀ : X₀ → Finset Cardinal.{u}} {L₀ : Ideal X₀}
  {d₁ : X₀ → ℕ} {H₀ : Finset Cardinal.{u} → ℕ}
theorem SiteScheduleWitness.return_spectrum
    (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hu : ℵ₀ < δ) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hf : ∀ γ ∈ F₀, γ < τ)
    (hd : ∀ F, d₀ ≤ H₀ F) :
    ∃ (X : Type u) (G : X → Finset Cardinal.{u}) (v : X → Cardinal.{u}) (L : Ideal X),
      ReturnedHeightFamily k μ B Y₀ i U V τ F₀ H₀ G v L := by
  classical
  let κ := max ℵ₀ #(Iio i)
  have hκ : κ < δ := max_lt hu ((mk_Iio_lt i (by simp)).trans_eq (mk_ord_toType δ))
  have hpκ (z) : κ < rowArray k z := by
    have hl : #(Point δ) ≤ #(Point δ × ℕ) :=
      mk_le_of_injective (f := fun t => (t,0)) fun _ _ h => congrArg Prod.fst h
    exact (hκ.trans_eq (mk_ord_toType δ).symm).trans_le hl |>.trans (rowArray_progressive hk hp z)
  choose v hv _ ht using fun x : ScreenIndex B τ =>
    (h.menu hY hk hp hw hB x.low (hd x.labels)).avoid
  let x₀ : ScreenIndex B τ := ScreenIndex.ofLabels hf
  have hs := h.screen_limit hY hk hp hw hB H₀ hd (le_max_left _ _)
    (le_max_right _ _) hpκ ht x₀
  let W (x : ScreenIndex B τ) := screenSignal B (U.fubini V) x.labels (H₀ x.labels)
  have hU := (h.emission.join h.source.ultra 0).ultra
  have hW (x) : (W x).IsUltrafilterDual := screenSignal_ultra hU
  obtain ⟨X,hX,hsize,L,hL,hvL,hwL⟩ := hs.fubini (rowArray_regular hk) hpκ hW
    (fun x => (ht x).initial_signal hk hp h.emission h.source.ultra)
  have hr (x : X) : screenUnion B F₀ ⊆ screenUnion B x.val.labels := by
    rw [← x.val.same]
    exact hX x.property
  refine ⟨X,fun x => x.val.labels,fun x => v x.val,L,hsize,fun x => x.val.low,hr,
    ?_,fun x => ht x.val,hL,hvL,hwL,?_⟩
  · intro x
    refine ⟨hv x.val,?_⟩
    intro hn
    have hl := pairedRow_generator hk hp hB hU (ht x.val).initial
    have hm := (h.menu hY hk hp hw hB x.val.low (hd x.val.labels)).outside hU
      (γ := v x.val) (fun _ hg => hr x ⟨_,hn,hg⟩)
    exact (hW x.val).not_small_and_compl_small _ ⟨hm,hl⟩
  exact ScheduledGraphValue.stable_sum (G₀ := fun x : X => x.val.labels)
    (d₁ := fun x : X => H₀ x.val.labels) (fun x => ht x.val) hk hp h.emission h.source.ultra
    (fun z => hsize.trans_lt (hpκ z)) hL hvL

end InfinitaryCombinatorics.PCF

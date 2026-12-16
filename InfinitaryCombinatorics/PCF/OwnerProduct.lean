import InfinitaryCombinatorics.PCF.OwnerVary

/-!
# Read the entire local endpoint spectrum without changing its owner law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R}

theorem SharedCutWitness.fixed_spectrum (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g)
    (hj : J.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le J)
    (hp : ∀ j, (p j).IsRegular)
    (hv : J.Eventually fun j => p j ∈ ownerSpectrum Z q (endpointCofs (g m)) j) :
    HasTrueCofinality (frame p J) (length (finStep (k i) (r m+1))) := by
  have ht : J.Eventually fun j => m ≤ h j :=
    he _ (((Ideal.finiteSet ℕ).pushforward e).eventually_mono ((w.owner_growth v) m)
      fun _ h' => h'.le)
  exact (w.select_spectra v hj he hp (t := fun _ => m) ht hv).mpr
    (.inl ⟨r m,J.eventually_of_forall (fun _ => rfl),rfl⟩)

/-- An overlap on a positive set of owners produces a common
regular selection on an extending ultrafilter. -/
theorem ownerSpectrum.avoid (hy : ∀ l, (y l).IsRegular)
    (hb : ∀ U : Ideal (Point δ), U.IsUltrafilterDual → J.Le U →
      ∀ p : Point δ → Cardinal.{u}, (∀ j, (p j).IsRegular) →
        U.Eventually (fun j => p j ∈ ownerSpectrum Z q y j) →
        U.Eventually (fun j => p j ∈ ownerSpectrum Z q y' j) → False) :
    J.Eventually fun j => Disjoint (ownerSpectrum Z q y j) (ownerSpectrum Z q y' j) := by
  classical
  rw [Ideal.eventually_iff_forall_ultrafilterDual_extension]
  intro U hu he
  rw [show (fun j => Disjoint (ownerSpectrum Z q y j) (ownerSpectrum Z q y' j)) =
      (fun j => ¬∃ τ, τ ∈ ownerSpectrum Z q y j ∧ τ ∈ ownerSpectrum Z q y' j) by
        funext j; simp [Set.disjoint_left]]
  let P (j : Point δ) := ∃ τ, τ ∈ ownerSpectrum Z q y j ∧ τ ∈ ownerSpectrum Z q y' j
  refine (hu.eventually_or_eventually_not P).resolve_left fun hp => ?_
  have ha (j : Point δ) : ∃ τ : Cardinal.{u}, τ.IsRegular ∧
      (P j → τ ∈ ownerSpectrum Z q y j ∧ τ ∈ ownerSpectrum Z q y' j) := by
    by_cases hj : P j
    · obtain ⟨τ,ht,ht'⟩ := hj
      exact ⟨τ,ownerSpectrum.regular hy ht,fun _ => ⟨ht,ht'⟩⟩
    exact ⟨y j,hy j,fun h => (hj h).elim⟩
  choose p hv using ha
  exact hb _ hu he p (fun j => (hv j).1)
    (U.eventually_mono hp fun j hj => ((hv j).2 hj).1)
    (U.eventually_mono hp fun j hj => ((hv j).2 hj).2)

end InfinitaryCombinatorics.PCF

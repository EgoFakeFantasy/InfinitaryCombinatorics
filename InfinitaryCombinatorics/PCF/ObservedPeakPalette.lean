import InfinitaryCombinatorics.PCF.ObservedPeakLaw

/-!
# Finitely many possible maximum responses to all cofinal source refinements
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
theorem ObservedColumn.palette (h : ObservedColumn k μ G S X d n)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hx : IsCofinal X) :
    (observedPalette k S X n).Finite ∧ (observedPalette k S X n).Nonempty := by
  obtain ⟨r,hr⟩ := h.peak hd hu hk hp hg hc hx
  refine ⟨(finite_Iic r).subset ?_,r,X,Subset.rfl,hx,hr⟩
  rintro m ⟨Y,hy,_,hm⟩
  exact ObservedPeak.mono_height hd hu h.observer.plateau.stationary hm hr hy

/-- The finite responses use genuine witnesses on the input X, but
their fixed-row property is on the observers S ∩ D. -/
structure ObservedSchedule (k : Point δ → Cardinal.{u}) (S X D : Set (Point δ))
    (n : ℕ) : Prop where
  club : IsClub D
  finite : (observedPalette k S X n).Finite
  active : (observedPalette k S X n).Nonempty
  lower : ∀ m ∈ observedPalette k S X n, n ≤ m
  read : ∀ m ∈ observedPalette k S X n, ∀ i ∈ S ∩ D, TailRowLevel k X i n m
  fixed : ∀ m ∈ observedPalette k S X n, ∀ i ∈ S ∩ D, ∀ U, CutLaw (S ∩ D) i U →
    HasTrueCofinality (frame (pairedRow k (fun _ => m)) U)
      (length (finStep (k i) (m+1)))

theorem ObservedSchedule.thin (h : ObservedSchedule k S X D n)
    (he : E ⊆ D) (hE : IsClub E) : ObservedSchedule k S X E n := by
  have ha : S ∩ E ⊆ S ∩ D := fun _ hi => ⟨hi.1,he hi.2⟩
  exact ⟨hE,h.finite,h.active,h.lower,fun m hm _ hi => h.read m hm _ (ha hi),
    fun m hm _ hi U hU => h.fixed m hm _ (ha hi) U (hU.enlarge ha)⟩

end InfinitaryCombinatorics.PCF

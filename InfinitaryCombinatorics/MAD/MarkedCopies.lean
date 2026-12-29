import InfinitaryCombinatorics.MAD.MarkedTraces

/-!
# Many marked copies with a common infinite trace

Only the cone above the chosen infinite set must be small. Pull back
that cone together with the prescribed exceptions along the injective
trace map. All copies then use the same countable stock of marked points.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal TopologicalSpace

variable {K : Type} [TopologicalSpace K]
  {T R H : Set (Set ℕ)}

/-- The finite inputs are exactly the old traces in each copy. -/
structure MarkedTraceCopies (T R H : Set (Set ℕ)) (mark : T → K) where
  D : Set ℕ
  infinite : D.Infinite
  stock : Set T
  countable : stock.Countable
  φ : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool
  ψ : (ℕ → Bool) → (ℕ → Bool) → K
  continuous : ∀ i, Continuous (φ i)
  injective : ∀ i, Function.Injective (φ i)
  marks : ∀ i, Continuous (ψ i)
  common : ∀ i x, D ⊆ {n | φ i x n = true}
  original : ∀ i x, {n | φ i x n = true} ∈ T ↔ x ∈ FiniteOnes
  exact_trace : ∀ i x, {n | φ i x n = true} ∈ R ↔ x ∈ FiniteOnes
  marked : ∀ i, ∀ x ∈ FiniteOnes, ∃ t ∈ stock, {n | φ i x n = true} = t.val ∧ ψ i x = mark t
  avoid : ∀ i, ∀ x ∉ FiniteOnes, {n | φ i x n = true} ∉ H
  finite_inter : ∀ i j, i ≠ j → (range (φ i) ∩ range (φ j)).Finite
  shared : ∀ i j, i ≠ j → ∀ x y, φ i x = φ j y →
    x ∈ FiniteOnes ∧ y ∈ FiniteOnes ∧ ψ i x = ψ j y

/-- Restrict a marked parametrization to the surviving coordinate copies.
An arbitrary mark space suffices once the parametrization is available. -/
theorem marked_copies_of_common (mark : T → K) (sub : T ⊆ R)
    {D : Set ℕ} (inf : D.Infinite) (cone : #{t ∈ R | D ⊆ t} < 𝔠) (few : #H < 𝔠)
    {f : (ℕ → Bool) → ℕ → Bool} {g : (ℕ → Bool) → K}
    (cf : Continuous f) (inj : Function.Injective f) (cg : Continuous g)
    (all : ∀ x, D ⊆ {n | f x n = true})
    (old : ∀ x ∈ FiniteOnes, ∃ t : T, {n | f x n = true} = t.val ∧ g x = mark t) :
    ∃ P : MarkedTraceCopies T R H mark, P.D = D := by
  let u (x : ℕ → Bool) := {n | f x n = true}
  have ui : Function.Injective u := by
    intro x y eq
    exact inj (funext fun n => Bool.eq_iff_iff.mpr (Set.ext_iff.mp eq n))
  let E := {t ∈ R | D ⊆ t} ∪ H
  have small : #E < 𝔠 := (mk_union_le _ _).trans_lt
    (add_lt_of_lt aleph0_le_continuum cone few)
  have pull : #(u ⁻¹' E) < 𝔠 := by
    rw [← mk_image_eq_of_injOn u _ ui.injOn]
    exact (mk_le_mk_of_subset (image_preimage_subset u E)).trans_lt small
  obtain ⟨d,good,overlap⟩ := cantor_avoid_small pull
  let stock := (Subtype.val : T → Set ℕ) ⁻¹' (u '' FiniteOnes)
  have countable : stock.Countable :=
    (countable_finiteOnes.image u).preimage Subtype.val_injective
  have fresh (i x) (h : x ∉ FiniteOnes) : u (d i x) ∉ E := (good i).2.2.2 x h
  have orig (i x) (hx : x ∈ FiniteOnes) : u (d i x) ∈ T := by
    obtain ⟨t,eq,_⟩ := old _ (((good i).2.2.1 x).mpr hx)
    exact (show u (d i x) = t.val from eq).symm ▸ t.property
  have test (i x) : u (d i x) ∈ R ↔ x ∈ FiniteOnes := by
    refine ⟨fun mem => ?_,fun hx => sub (orig i x hx)⟩
    by_contra inf'
    exact fresh i x inf' (Or.inl ⟨mem,all _⟩)
  refine ⟨⟨D,inf,stock,countable,(fun i => f ∘ d i),(fun i => g ∘ d i),
    (fun i => cf.comp (good i).1),(fun i => inj.comp (good i).2.1),
    (fun i => cg.comp (good i).1),(fun _ _ => all _),
    (fun i x => ⟨fun mem => (test i x).mp (sub mem),orig i x⟩),test,?_,
    (fun i x hx mem => fresh i x hx (Or.inr mem)),?_,?_⟩,rfl⟩
  · intro i x hx
    have hd := ((good i).2.2.1 x).mpr hx
    obtain ⟨t,eq,markeq⟩ := old _ hd
    exact ⟨t,⟨d i x,hd,eq⟩,eq,markeq⟩
  · intro i j ne
    apply ((overlap i j ne).1.image f).subset
    rintro _ ⟨⟨x,rfl⟩,⟨y,eq⟩⟩
    exact ⟨d i x,⟨mem_range_self x,y,inj eq⟩,rfl⟩
  intro i j ne x y eq
  have same : d i x = d j y := inj eq
  have h : d i x ∈ FiniteOnes :=
    (overlap i j ne).2 ⟨mem_range_self x,y,same.symm⟩
  exact ⟨((good i).2.2.1 x).mp h,((good j).2.2.1 y).mp (same ▸ h),congrArg g same⟩

/-- A splitting trace family with small upper cones has continuum many
copies for any Polish marks and any prescribed small exceptional family. -/
theorem marked_copies_of_splitting [PolishSpace K] (split : R0.Splitting T)
    (mark : T → K) (sub : T ⊆ R)
    (cone : ∀ D : Set ℕ, D.Infinite → #{t ∈ R | D ⊆ t} < 𝔠) (few : #H < 𝔠) :
    Nonempty (MarkedTraceCopies T R H mark) := by
  obtain ⟨D,_,_,inf,cf,inj,cg,all,old⟩ := marked_common_of_splitting split mark
  obtain ⟨P,_⟩ := marked_copies_of_common mark sub inf (cone D inf) few cf inj cg all old
  exact ⟨P⟩

end InfinitaryCombinatorics.MADTheory

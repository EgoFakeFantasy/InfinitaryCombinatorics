import InfinitaryCombinatorics.MAD.HistoryAnswers
import InfinitaryCombinatorics.MAD.ClosedGDeltaSelection

/-!
# Adaptive closed Gδ covers of the Stone–Čech remainder

A full cover of the remainder permits an arbitrary admissible P⁺
ideal. Each question can use its own finite-to-one map. The pieces
may overlap, and a later question can use the piece chosen earlier.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Filter FreeUltra Invariants Cardinal
universe u v

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {R : Type v}

/-- A full cover lets us use the image of an ultrafilter extending the
dual ideal filter directly. -/
theorem select_closed_gdelta_cover (hj : Admissible J)
    (hp : PositivePseudointersections J) {p : ℕ → ℕ} (fto : FiniteToOne p)
    {F : R → Set FreeUltra} (closed : ∀ r, IsClosed (F r)) (gd : ∀ r, IsGδ (F r))
    (cover : (⋃ r, F r) = Set.univ) :
    ∃ r, ∃ S : Set ℕ, Positive J S ∧ shadow (p '' S) ⊆ F r := by
  have : (dual J).NeBot := (dual_neBot_iff J).mpr hj.1
  let q := Ultrafilter.of (dual J)
  have le : (q : Filter ℕ) ≤ dual J := Ultrafilter.of_le _
  have free : (Ultrafilter.map p q : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    intro s hs
    exact le (show p ⁻¹' s ∈ dual J from
      hj.finite_small (a := p ⁻¹' sᶜ) (fto _ (mem_cofinite.mp hs)))
  let b : FreeUltra := ⟨Ultrafilter.map p q,free⟩
  obtain ⟨r,hr⟩ := mem_iUnion.mp (show b ∈ ⋃ r, F r by rw [cover]; exact mem_univ _)
  have hit (V) (hv : V ∈ b.val) : Positive J (Set.univ ∩ p ⁻¹' V) := by
    intro sm
    have good : Set.univ ∩ p ⁻¹' V ∈ (q : Filter ℕ) := inter_mem univ_mem hv
    have out : (Set.univ ∩ p ⁻¹' V)ᶜ ∈ dual J := by rwa [mem_dual,compl_compl]
    exact (Filter.nonempty_of_mem (inter_mem good (le out))).ne_empty (inter_compl_self _)
  obtain ⟨S,_,pos,inside⟩ := positive_shadow_of_cluster hj hp (closed r) (gd r) hr hit
  exact ⟨r,S,pos,inside⟩

theorem ADMod.escapes_closed_gdelta (ha : ADMod J A) (hj : Admissible J)
    {p : ℕ → ℕ} (fto : FiniteToOne p) {F : R → Set FreeUltra}
    (closed : ∀ r, IsClosed (F r)) (gd : ∀ r, IsGδ (F r)) (cover : (⋃ r, F r) = Set.univ) :
    EscapesExtensions J A {s | ∃ r, shadow (p '' s) ⊆ F r} := by
  intro K le hf proper
  have hk : Admissible K :=
    ⟨fun sm => proper (le_generatedMod K A _ sm),fun n => le _ (hj.2 n)⟩
  have active : ADMod K {a ∈ A | Positive K a} :=
    adMod_active_of_pairwise fun _ m _ n ne => le _ (ha.2 _ m _ n ne)
  have plus := active.generatedMod_pPlus hk hf.positivePseudointersections
  rw [generatedMod_active] at plus
  obtain ⟨r,S,pos,inside⟩ := select_closed_gdelta_cover (generatedMod_admissible hk proper)
    plus fto closed gd cover
  exact ⟨S,⟨r,inside⟩,pos⟩

private theorem shadow_image_down {s t : Set ℕ} (al : AlmostSubset t s) (p : ℕ → ℕ) :
    shadow (p '' t) ⊆ shadow (p '' s) := by
  apply shadow_subset.mpr
  apply (al.image p).subset
  rintro _ ⟨⟨i,hi,rfl⟩,out⟩
  exact ⟨i,⟨hi,fun mem => out (mem_image_of_mem p mem)⟩,rfl⟩

variable {I : Type} [LinearOrder I] [WellFoundedLT I] {Q : Type u}
    {B : Q → Type v} {F : ∀ q, B q → Set FreeUltra} {p : Q → ℕ → ℕ}

private theorem cover_nonempty (cover : ∀ q, (⋃ r, F q r) = Set.univ) (q : Q) : Nonempty (B q) := by
  obtain ⟨b,_⟩ := FreeUltra.nonempty_iff.mpr (infinite_univ : (Set.univ : Set ℕ).Infinite)
  obtain ⟨r,_⟩ := mem_iUnion.mp (show b ∈ ⋃ r, F q r by rw [cover q]; exact mem_univ _)
  exact ⟨r⟩

theorem OrthogonalSelection.adaptive_closed_gdelta (sel : OrthogonalSelection J A I)
    (ha : ADMod J A) (hj : Admissible J) (fto : ∀ q, FiniteToOne (p q))
    (closed : ∀ q r, IsClosed (F q r)) (gd : ∀ q r, IsGδ (F q r))
    (cover : ∀ q, (⋃ r, F q r) = Set.univ) (ask : ∀ i : I, (Iio i → (Σ q, B q)) → Q) :
    ∃ S : Set ℕ, Positive J S ∧ (∀ a ∈ A, (S ∩ a).Finite) ∧
      ∃ a : I → (Σ q, B q), ∀ i, (a i).1 = ask i (fun j => a j.val) ∧
        shadow (p (a i).1 '' S) ⊆ F (a i).1 (a i).2 :=
  sel.answers hj ask (fun q r => {s | shadow (p q '' s) ⊆ F q r}) (cover_nonempty cover)
    (fun q _ _ mem _ sub => (shadow_image_down sub (p q)).trans mem)
    (fun q => ha.escapes_closed_gdelta hj (fto q) (closed q) (gd q) (cover q))

theorem ADMod.positive_adaptive_closed_gdelta_of_lt_p (ha : ADMod J A) (hj : Admissible J)
    (hf : FSigma J) {Y : Set ℕ} (hy : Positive (generatedMod J A) Y)
    (size : #I < pseudoIntersectionNumber) (fto : ∀ q, FiniteToOne (p q))
    (closed : ∀ q r, IsClosed (F q r)) (gd : ∀ q r, IsGδ (F q r))
    (cover : ∀ q, (⋃ r, F q r) = Set.univ) (ask : ∀ i : I, (Iio i → (Σ q, B q)) → Q) :
    ∃ S ⊆ Y, Positive (generatedMod J A) S ∧
      ∃ a : I → (Σ q, B q), ∀ i, (a i).1 = ask i (fun j => a j.val) ∧
        shadow (p (a i).1 '' S) ⊆ F (a i).1 (a i).2 :=
  ha.positive_answers_of_lt_p hj hf hy size ask (fun q r => {s | shadow (p q '' s) ⊆ F q r})
    (cover_nonempty cover) (fun q _ _ mem _ sub => (shadow_image_down sub (p q)).trans mem)
    (fun q => ha.escapes_closed_gdelta hj (fto q) (closed q) (gd q) (cover q))

end InfinitaryCombinatorics.MADTheory

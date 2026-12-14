import InfinitaryCombinatorics.MAD.OrbitExtension

/-!
# Finite support at the limit of an orbit construction

Only the two seeds and the letters of one finite word have to be
captured in a common earlier stage. No countability assumption on the
index set, cofinality argument, or regularity of the continuum is used.
-/

namespace InfinitaryCombinatorics.MADTheory.Orbit
open Set

variable {I X : Type} [LinearOrder I]

private def frame (f : I → X) (H : Set X) (i : I) : Set X :=
  insert (f i) (H ∪ f '' Iio i)

private theorem frame_mono (f : I → X) (H : Set X) : Monotone (frame f H) := by
  intro i j hij x hx
  rcases hij.eq_or_lt with rfl | hlt
  · exact hx
  rcases hx with rfl | h | ⟨k,hk,rfl⟩
  · exact Or.inr (Or.inr ⟨i,hlt,rfl⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨k,lt_trans hk hlt,rfl⟩)

private theorem capture {f : I → X} {H : Set X} {x : X} {J : Set I}
    (hx : x ∈ H ∪ f '' J) {i : I} (hi : i ∈ J) :
    ∃ j ∈ J, i ≤ j ∧ x ∈ frame f H j := by
  rcases hx with h | ⟨k,hk,rfl⟩
  · exact ⟨i,hi,le_rfl,Or.inr (Or.inl h)⟩
  rcases le_total i k with h | h
  · exact ⟨k,hk,h,mem_insert _ _⟩
  · exact ⟨i,hi,le_rfl,frame_mono f H h (mem_insert _ _)⟩

private theorem capture_word {f : I → Shift} {J : Set I} {w : Word}
    (hw : Over (f '' J) w) (i : I) (hi : i ∈ J) :
    ∃ j ∈ J, i ≤ j ∧ Over (frame f ∅ j) w := by
  induction w with
  | nil => exact ⟨i,hi,le_rfl,over_nil⟩
  | cons l w ih =>
    obtain ⟨hl,h⟩ := over_cons.mp hw
    obtain ⟨k,hk,hik,hk'⟩ := ih h
    obtain ⟨j,hj,hkj,hj'⟩ := capture (H := ∅) (f := f) (Or.inr hl) hk
    exact ⟨j,hj,hik.trans hkj,over_cons.mpr ⟨hj',hk'.mono (frame_mono f ∅ hkj)⟩⟩

theorem Good.past {A : Set (Set ℕ)} (ha : ADFamily A)
    (f : I → Shift) (b : I → Set ℕ) (J : Set I)
    (h : ∀ i ∈ J, Good (insert (f i) (f '' Iio i)) (insert (b i) (A ∪ b '' Iio i))) :
    Good (f '' J) (A ∪ b '' J) := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simpa using Good.initial ha
  have hj (j : I) (hm : j ∈ J) : Good (frame f ∅ j) (frame b A j) := by
    simpa [frame] using h j hm
  refine ⟨ad_past b ha J (fun j hm => (h j hm).ad),?_,?_⟩
  · intro w hw hr p hp
    obtain ⟨j,hm,_,hk⟩ := capture_word hw i hi
    exact (hj j hm).free hk hr hp
  · rintro w hw hr p q ⟨a,ha',hp⟩ ⟨c,hc,hq⟩ he
    obtain ⟨j,hm,_,hk⟩ := capture_word hw i hi
    obtain ⟨k,hk',hjk,hka⟩ := capture ha' hm
    obtain ⟨m,hm',hkm,hmc⟩ := capture hc hk'
    exact (hj m hm').sep (hk.mono (frame_mono f ∅ (hjk.trans hkm))) hr
      ⟨a,frame_mono b A hkm hka,hp⟩ ⟨c,hmc,hq⟩ he

end InfinitaryCombinatorics.MADTheory.Orbit

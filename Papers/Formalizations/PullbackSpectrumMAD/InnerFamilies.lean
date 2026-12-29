import Formalizations.PullbackSpectrumMAD.HeightCompletion

namespace PullbackSpectrumMAD
open Set

abbrev Source := Node ⊕ Height
abbrev Target := Row ⊕ Height

def sumSet {X Y : Type} (a : Set X) (b : Set Y) : Set (X ⊕ Y) :=
  Sum.inl '' a ∪ Sum.inr '' b

@[simp] theorem inl_mem_sumSet {X Y : Type} {a : Set X} {b : Set Y} {x : X} :
    Sum.inl x ∈ sumSet a b ↔ x ∈ a := by simp [sumSet]
@[simp] theorem inr_mem_sumSet {X Y : Type} {a : Set X} {b : Set Y} {x : Y} :
    Sum.inr x ∈ sumSet a b ↔ x ∈ b := by simp [sumSet]

theorem sumSet_eq {X Y : Type} {a c : Set X} {b d : Set Y} :
    sumSet a b = sumSet c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    exact ⟨Set.ext fun x => by simpa using Set.ext_iff.mp h (Sum.inl x),
      Set.ext fun y => by simpa using Set.ext_iff.mp h (Sum.inr y)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem sumSet_inter {X Y : Type} (a c : Set X) (b d : Set Y) :
    sumSet a b ∩ sumSet c d = sumSet (a∩c) (b∩d) := by
  ext x
  cases x <;> simp

theorem sumSet_finite {X Y : Type} {a : Set X} {b : Set Y} (ha : a.Finite) (hb : b.Finite) :
    (sumSet a b).Finite := (ha.image _).union (hb.image _)

theorem sumSet_infinite_left {X Y : Type} {a : Set X} {b : Set Y} (ha : a.Infinite) :
    (sumSet a b).Infinite := (ha.image Sum.inl_injective.injOn).mono subset_union_left

theorem sumSet_infinite_right {X Y : Type} {a : Set X} {b : Set Y} (hb : b.Infinite) :
    (sumSet a b).Infinite := (hb.image Sum.inr_injective.injOn).mono subset_union_right

theorem sumSet_almost {X Y : Type} {a c : Set X} {b d : Set Y}
    (h : AlmostSubset a c) (h' : AlmostSubset b d) :
    AlmostSubset (sumSet a b) (sumSet c d) := by
  exact (sumSet_finite h h').subset (by intro x; cases x <;> simp)

def leftFamily {X Y : Type} (A : Set (Set X)) : Set (Set (X ⊕ Y)) :=
  (fun a => sumSet a ∅) '' A

def rightFamily {X Y : Type} (B : Set (Set Y)) : Set (Set (X ⊕ Y)) :=
  (fun b => sumSet ∅ b) '' B

theorem sumFamily_maxAD {X Y : Type} {A : Set (Set X)} {B : Set (Set Y)}
    (hA : MaxAD A) (hB : MaxAD B) : MaxAD (leftFamily (Y:=Y) A ∪ rightFamily (X:=X) B) := by
  refine ⟨?_,?_⟩
  · refine ⟨?_,?_⟩
    · rintro _ (⟨a,ha,rfl⟩|⟨b,hb,rfl⟩)
      · exact sumSet_infinite_left (hA.1.1 _ ha)
      · exact sumSet_infinite_right (hB.1.1 _ hb)
    · rintro _ (⟨a,ha,rfl⟩|⟨b,hb,rfl⟩) _ (⟨c,hc,rfl⟩|⟨d,hd,rfl⟩) hn
      · rw [sumSet_inter]
        exact sumSet_finite (hA.1.2 a ha c hc (fun he => hn (by rw [he]))) (by simp)
      · rw [sumSet_inter]
        exact sumSet_finite (by simp) (by simp)
      · rw [sumSet_inter]
        exact sumSet_finite (by simp) (by simp)
      · rw [sumSet_inter]
        exact sumSet_finite (by simp) (hB.1.2 b hb d hd (fun he => hn (by rw [he])))
  · intro s hs
    let a := Sum.inl ⁻¹' s
    let b := Sum.inr ⁻¹' s
    have he : s = sumSet a b := by ext x; cases x <;> simp [a,b]
    by_cases h : a.Infinite
    · obtain ⟨c,hc,hi⟩ := hA.2 a h
      refine ⟨sumSet c ∅,Or.inl ⟨c,hc,rfl⟩,?_⟩
      rw [he,sumSet_inter]
      exact sumSet_infinite_left hi
    · have hb : b.Infinite := by
        by_contra hn
        exact hs (he ▸ sumSet_finite (not_infinite.mp h) (not_infinite.mp hn))
      obtain ⟨d,hd,hi⟩ := hB.2 b hb
      refine ⟨sumSet ∅ d,Or.inr ⟨d,hd,rfl⟩,?_⟩
      rw [he,sumSet_inter]
      exact sumSet_infinite_right hi

def heightAt (C C' : Set (Set Row)) (h : ℕ) : Set (Set Row) := if h=0 then C else C'

def heightActors (C C' : Set (Set Row)) (V : Set (Set FullHeight)) : Set (Set Height) :=
  LevelFamily (heightAt C C') ∪ halfTrace '' V

@[simp] theorem heightAt_zero (C C' : Set (Set Row)) : heightAt C C' 0 = C := by simp [heightAt]
theorem heightAt_pos (C C' : Set (Set Row)) {h : ℕ} (hp : h≠0) : heightAt C C' h = C' := by simp [heightAt,hp]

theorem heightZero_mem {C C' : Set (Set Row)} {V : Set (Set FullHeight)}
    {a : Set Row} (ha : a ∈ C) : heightLift 0 a ∈ heightActors C C' V :=
  Or.inl ⟨0,a,by simpa using ha,rfl⟩

@[simp] theorem heightSection_lift (n : ℕ) (a : Set Row) :
    heightSection n (heightLift n a) = a := by ext x; simp [heightSection]

theorem heightLift_injective (n : ℕ) : Function.Injective (heightLift n) := by
  intro a b he
  simpa using congrArg (heightSection n) he

noncomputable def gluePart (C D : Set (Set Row)) (u : Set Height) : Set Row := by
  classical
  exact if u ∈ heightLift 0 '' (C \ D) then heightSection 0 u else ∅

theorem gluePart_eq {C D : Set (Set Row)} {u : Set Height} :
    gluePart C D u = ∅ ∨ ∃ a ∈ C \ D, u = heightLift 0 a ∧ gluePart C D u = a := by
  classical
  unfold gluePart
  split
  next h =>
    obtain ⟨a,ha,rfl⟩ := h
    exact Or.inr ⟨a,ha,rfl,heightSection_lift _ _⟩
  next h => exact Or.inl rfl

theorem gluePart_at {C D : Set (Set Row)} {a : Set Row} (ha : a ∈ C \ D) :
    gluePart C D (heightLift 0 a) = a := by
  classical
  simp [gluePart,show heightLift 0 a ∈ heightLift 0 '' (C \ D) from ⟨a,ha,rfl⟩]

theorem gluePart_empty_of_not {C D : Set (Set Row)} {u : Set Height}
    (hn : u ∉ heightLift 0 '' (C \ D)) : gluePart C D u = ∅ := by
  classical
  simp [gluePart,hn]

noncomputable def glued (C D : Set (Set Row)) (u : Set Height) : Set Target :=
  sumSet (gluePart C D u) u

theorem glued_injective (C D : Set (Set Row)) : Function.Injective (glued C D) := by
  intro u v e
  exact (sumSet_eq.mp e).2

noncomputable def targetActors (C D : Set (Set Row)) (E : Set (Set Height)) : Set (Set Target) :=
  leftFamily D ∪ glued C D '' E

theorem targetActors_maxAD {C D : Set (Set Row)} {E : Set (Set Height)}
    (hC : MaxAD C) (hDC : D ⊆ C) (hE : MaxAD E)
    (hzero : ∀ a ∈ C, heightLift 0 a ∈ E) : MaxAD (targetActors C D E) := by
  refine ⟨?_,?_⟩
  · refine ⟨?_,?_⟩
    · rintro _ (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)
      · exact sumSet_infinite_left (hC.1.1 _ (hDC ha))
      · exact sumSet_infinite_right (hE.1.1 _ ha)
    · rintro _ (⟨a,ha,rfl⟩|⟨u,hu,rfl⟩) _ (⟨b,hb,rfl⟩|⟨v,hv,rfl⟩) hn
      · rw [sumSet_inter]
        exact sumSet_finite (hC.1.2 a (hDC ha) b (hDC hb) (fun he => hn (by rw [he]))) (by simp)
      · unfold glued
        rw [sumSet_inter]
        apply sumSet_finite _ (by simp)
        rcases gluePart_eq (C:=C) (D:=D) (u:=v) with h|⟨b,hb,_,h⟩
        · simp [h]
        · rw [h]
          exact hC.1.2 _ (hDC ha) _ hb.1 (fun e => hb.2 (e ▸ ha))
      · unfold glued
        rw [sumSet_inter]
        apply sumSet_finite _ (by simp)
        rcases gluePart_eq (C:=C) (D:=D) (u:=u) with h|⟨a,ha,_,h⟩
        · simp [h]
        · rw [h]
          exact hC.1.2 _ ha.1 _ (hDC hb) (fun e => ha.2 (e.symm ▸ hb))
      · have hne : u ≠ v := fun e => hn (congrArg (glued C D) e)
        unfold glued
        rw [sumSet_inter]
        apply sumSet_finite _ (hE.1.2 _ hu _ hv hne)
        rcases gluePart_eq (C:=C) (D:=D) (u:=u) with h|⟨a,ha,he,h⟩
        · simp [h]
        rcases gluePart_eq (C:=C) (D:=D) (u:=v) with k|⟨b,hb,he',k⟩
        · simp [k]
        rw [h,k]
        exact hC.1.2 a ha.1 b hb.1 (fun e => hne (by rw [he,he',e]))
  · intro s hs
    obtain ⟨a,ha,hi⟩ := (sumFamily_maxAD hC hE).2 s hs
    rcases ha with ⟨b,hb,rfl⟩|⟨u,hu,rfl⟩
    · by_cases hbD : b ∈ D
      · exact ⟨sumSet b ∅,Or.inl ⟨b,hbD,rfl⟩,hi⟩
      · refine ⟨glued C D (heightLift 0 b),Or.inr ⟨_,hzero b hb,rfl⟩,hi.mono ?_⟩
        refine inter_subset_inter_right _ ?_
        unfold glued
        rw [gluePart_at ⟨hb,hbD⟩]
        intro x hx
        cases x <;> simp_all
    · refine ⟨glued C D u,Or.inr ⟨_,hu,rfl⟩,hi.mono (inter_subset_inter_right _ ?_)⟩
      intro x hx
      cases x <;> simp_all [glued]

end PullbackSpectrumMAD

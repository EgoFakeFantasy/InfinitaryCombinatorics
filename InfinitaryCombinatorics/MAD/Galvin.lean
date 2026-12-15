import InfinitaryCombinatorics.MAD.Happy

/-!
# Fusion and Galvin's lemma for a happy family

Only the reservoirs are required to be positive. The branches range over
**all** infinite subsets, as in Mathias, *Happy families* (1977), §1.
-/

namespace InfinitaryCombinatorics
open Set

namespace SetIdeal

variable {J : SetIdeal ℕ} {x y : Set ℕ}

/-- The tail after a stem, including the empty-stem case. -/
def after (x : Set ℕ) (s : Finset ℕ) : Set ℕ :=
  {n | n ∈ x ∧ ∀ i ∈ s, i < n}

@[simp] theorem after_empty (x : Set ℕ) : after x ∅ = x := by
  ext n
  simp [after]

theorem Positive.after (h : J.Positive x) (hj : J.Admissible) (s : Finset ℕ) :
    J.Positive (SetIdeal.after x s) := by
  apply h.mono_almost hj
  apply (finite_Iic (s.sup id)).subset
  rintro n ⟨hm,hn⟩
  exact le_of_not_gt fun hlt => hn ⟨hm,fun i hi =>
    lt_of_le_of_lt (Finset.le_sup (f := id) hi) hlt⟩

theorem Positive.minus (h : J.Positive x) (hy : J.Small (· ∈ y)) : J.Positive (x \ y) := by
  intro hx
  exact h (J.subset_small (J.union_small hx hy) fun i hi =>
    or_iff_not_imp_right.mpr fun hn => ⟨hi,hn⟩)

theorem Positive.infinite (h : J.Positive x) (hj : J.Admissible) : x.Infinite :=
  fun hf => h (hj.finite_small hf)

/-- Dense and downward closed for thinning positive reservoirs of an ideal. -/
def DenseThin (J : SetIdeal ℕ) (D : Set ℕ → Prop) : Prop :=
  (∀ ⦃x y⦄, y ⊆ x → D x → D y) ∧
    ∀ ⦃x⦄, J.Positive x → ∃ y ⊆ x, J.Positive y ∧ D y

private theorem dense_finite {ι : Type*} {D : ι → Set ℕ → Prop}
    (hD : ∀ i, J.DenseThin (D i)) (t : Finset ι) (hx : J.Positive x) :
    ∃ y ⊆ x, J.Positive y ∧ ∀ i ∈ t, D i y := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨x,Subset.rfl,hx,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨y,hy,hp,hd⟩ := ih
    obtain ⟨z,hz,hq,he⟩ := (hD i).2 hp
    refine ⟨z,hz.trans hy,hq,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact he
    · exact (hD j).1 hz (hd j hj)

/-- Simultaneous fusion over all stems with bounded codes. The upper bound for
the second parameter is zero at the empty stem; otherwise it is the maximum. -/
theorem Happy.fusion (hh : J.Happy) (hx : J.Positive x)
    {D : Finset ℕ → ℕ → Set ℕ → Prop} (h : ∀ s i, J.DenseThin (D s i)) :
    ∃ y ⊆ x, J.Positive y ∧ ∀ s : Finset ℕ, ↑s ⊆ y →
      ∀ i ≤ s.sup id, D s i (after y s) := by
  let P := {a : Set ℕ // J.Positive a}
  let t (n : ℕ) := ((Finset.range (n+1)).powerset).product (Finset.range (n+1))
  choose v hv hp hd using fun n (a : P) =>
    dense_finite (D := fun p : Finset ℕ × ℕ => D p.1 p.2)
      (fun p => h p.1 p.2) (t n) a.property
  let r (n : ℕ) (a : P) : P := ⟨v n a,hp n a⟩
  let q (n : ℕ) : P := Nat.rec ⟨x,hx⟩ r n
  let Q (n : ℕ) := (q (n+1)).val
  have hQ : Antitone Q := antitone_nat_of_succ_le fun n => hv (n+1) (q (n+1))
  obtain ⟨y,hy,hy',hf⟩ := (happy_iff_diagonal hh.1).mp hh Q hQ (fun n => (q (n+1)).property)
  refine ⟨y,hy.trans (hv 0 (q 0)),hy',fun s hs i hi => ?_⟩
  have mem : (s,i) ∈ t (s.sup id) := by
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩
  refine (h s i).1 ?_ (hd _ (q (s.sup id)) (s,i) mem)
  change after y s ⊆ Q (s.sup id)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hy
  · have he : s.sup id = s.max' hne :=
      le_antisymm (Finset.sup_le fun j hj => s.le_max' j hj)
        (Finset.le_sup (f := id) (s.max'_mem hne))
    rw [he]
    exact fun j hj => hf _ (hs (s.max'_mem hne)) _ hj.1 (hj.2 _ (s.max'_mem hne))

/-- Initial segment in the natural order on ℕ. -/
def Prefix (s : Finset ℕ) (x : Set ℕ) : Prop :=
  ↑s ⊆ x ∧ ∀ i ∈ s, ∀ j ∈ x, j ∉ s → i < j

private def Accepts (R : Set (Finset ℕ)) (s : Finset ℕ) (x : Set ℕ) : Prop :=
  ∀ y ⊆ x, y.Infinite → ∃ t, Prefix t y ∧ s ∪ t ∈ R

private def Rejects (J : SetIdeal ℕ) (R : Set (Finset ℕ)) (s : Finset ℕ) (x : Set ℕ) : Prop :=
  ∀ y ⊆ x, J.Positive y → ¬ Accepts R s y

private theorem decide_dense (J : SetIdeal ℕ) (R : Set (Finset ℕ)) (s : Finset ℕ) :
    J.DenseThin (fun x => Accepts R s x ∨ Rejects J R s x) := by
  constructor
  · intro x y h
    exact Or.imp (fun ha t ht => ha t (ht.trans h)) (fun hr t ht => hr t (ht.trans h))
  · intro x hx
    by_cases hr : Rejects J R s x
    · exact ⟨x,Subset.rfl,hx,.inr hr⟩
    · unfold Rejects at hr
      push Not at hr
      obtain ⟨y,hy,hp,ha⟩ := hr
      exact ⟨y,hy,hp,.inl ha⟩

private theorem forbidden_small {s : Finset ℕ} {R : Set (Finset ℕ)}
    (hr : Rejects J R s (after x s)) :
    J.Small (· ∈ {i ∈ after x s | Accepts R (insert i s) (after x (insert i s))}) := by
  by_contra hp
  apply hr {i ∈ after x s | Accepts R (insert i s) (after x (insert i s))} (fun _ h => h.1) hp
  intro z hz hinf
  let i := sInf z
  have hi : i ∈ z := Nat.sInf_mem hinf.nonempty
  have first (j) (hj : j ∈ z) (hn : j ≠ i) : i < j :=
    lt_of_le_of_ne (Nat.sInf_le hj) (Ne.symm hn)
  have sub : z \ {i} ⊆ after x (insert i s) := by
    rintro j ⟨hj,hn⟩
    refine ⟨(hz hj).1.1,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact first _ hj hn
    · exact (hz hj).1.2 _ hk
  obtain ⟨t,⟨ht,hu⟩,ht'⟩ := (hz hi).2 _ sub (hinf.diff (finite_singleton _))
  refine ⟨insert i t,⟨?_,?_⟩,by simpa using ht'⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact (ht hj).1
  · intro k hk j hj hn
    simp only [Finset.mem_insert,not_or] at hn
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact first _ hj hn.1
    · exact hu k hk j ⟨hj,hn.1⟩ hn.2

private theorem reject_dense (J : SetIdeal ℕ) (R : Set (Finset ℕ)) (x : Set ℕ) (s : Finset ℕ) :
    J.DenseThin (fun y => Rejects J R s (after x s) →
      ∀ i ∈ y, i ∈ after x s → ¬ Accepts R (insert i s) (after x (insert i s))) := by
  refine ⟨fun _ _ h ha hr i hi => ha hr i (h hi),fun y hy => ?_⟩
  by_cases hr : Rejects J R s (after x s)
  · exact ⟨_,diff_subset,hy.minus (forbidden_small hr),fun _ _ hi h a => hi.2 ⟨h,a⟩⟩
  · exact ⟨_,Subset.rfl,hy,fun h => (hr h).elim⟩

/-- Galvin's lemma relative to a happy family. In the second alternative
an initial segment is required, not just some finite subset. -/
theorem Happy.galvin (hh : J.Happy) (hx : J.Positive x) (R : Set (Finset ℕ)) :
    ∃ y ⊆ x, J.Positive y ∧
      ((∀ s : Finset ℕ, ↑s ⊆ y → s ∉ R) ∨
       (∀ z ⊆ y, z.Infinite → ∃ s, Prefix s z ∧ s ∈ R)) := by
  obtain ⟨y,hy,hp,hd⟩ := hh.fusion hx (fun s _ => decide_dense J R s)
  have dec (s : Finset ℕ) (hs : ↑s ⊆ y) := hd s hs 0 (Nat.zero_le _)
  rcases dec ∅ (by simp) with ha | hr
  · refine ⟨y,hy,hp,.inr ?_⟩
    simpa [Accepts] using ha
  obtain ⟨z,hz,hq,hf⟩ := hh.fusion hp (fun s _ => reject_dense J R y s)
  have reject (s : Finset ℕ) (h : ↑s ⊆ z) : Rejects J R s (after y s) := by
    induction s using Finset.induction_on_max with
    | empty => exact hr
    | insert i s hlt ih =>
      have hi : i ∈ z := h (Finset.mem_insert_self i s)
      have hs : ↑s ⊆ z := fun _ hm => h (Finset.mem_insert_of_mem hm)
      exact (dec _ (h.trans hz)).resolve_left
        (hf s hs 0 (Nat.zero_le _) (ih hs) i ⟨hi,hlt⟩ ⟨hz hi,hlt⟩)
  refine ⟨z,hz.trans hy,hq,.inl ?_⟩
  intro s hs hm
  apply reject s hs _ Subset.rfl (hp.after hh.1 s)
  exact fun t _ _ => ⟨∅,by simp [Prefix],by simpa using hm⟩

end SetIdeal
end InfinitaryCombinatorics

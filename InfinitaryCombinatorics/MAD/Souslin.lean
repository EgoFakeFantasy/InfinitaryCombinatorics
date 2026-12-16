import InfinitaryCombinatorics.MAD.Galvin

/-!
# Completely Ramsey sets and the Souslin operation

A direct fusion proof of the closure assertions of Mathias, *Happy families*
(1977), Theorem 4.4. For every happy family we make decisions at the original
stem and for every infinite continuation, not just the positive ones.
-/

namespace InfinitaryCombinatorics
open Set

namespace SetIdeal

variable {J : SetIdeal ℕ} {E F : Set (Set ℕ)} {x y : Set ℕ} {s t : Finset ℕ}

/-- Every infinite continuation of the given stem belongs to the set. -/
def Forces (s : Finset ℕ) (x : Set ℕ) (E : Set (Set ℕ)) : Prop :=
  ∀ z ⊆ x, z.Infinite → ↑s ∪ z ∈ E

def Decides (s : Finset ℕ) (x : Set ℕ) (E : Set (Set ℕ)) : Prop :=
  Forces s x E ∨ Forces s x Eᶜ

/-- Mathias 1.3: positive thinning without extending the stem. We allow
reservoirs overlapping or below the stem too, since finite initial segments
may always be discarded. -/
def CompletelyRamsey (J : SetIdeal ℕ) (E : Set (Set ℕ)) : Prop :=
  ∀ s x, J.Positive x → ∃ y ⊆ x, J.Positive y ∧ Decides s y E

theorem Forces.mono (h : Forces s x E) (hy : y ⊆ x) : Forces s y E :=
  fun _ hz => h _ (hz.trans hy)

theorem Decides.mono (h : Decides s x E) (hy : y ⊆ x) : Decides s y E :=
  h.imp (fun ha => ha.mono hy) (fun ha => ha.mono hy)

theorem CompletelyRamsey.compl (h : J.CompletelyRamsey E) : J.CompletelyRamsey Eᶜ := by
  intro s x hx
  obtain ⟨y,hy,hp,hd⟩ := h s x hx
  exact ⟨_,hy,hp,by simpa [Decides,or_comm] using hd⟩

private def Unavoidable (J : SetIdeal ℕ) (s : Finset ℕ) (x : Set ℕ)
    (E : Set (Set ℕ)) : Prop :=
  ∀ y ⊆ x, J.Positive y → ∃ z ⊆ y, z.Infinite ∧ ↑s ∪ z ∈ E

private theorem Unavoidable.mono (h : J.Unavoidable s x E) (hy : y ⊆ x) :
    J.Unavoidable s y E := fun _ hz => h _ (hz.trans hy)

private theorem dense_unavoidable (J : SetIdeal ℕ) (s : Finset ℕ) (E : Set (Set ℕ)) :
    J.DenseThin (fun x => J.Unavoidable s x E ∨ Forces s x Eᶜ) := by
  refine ⟨fun _ _ h => Or.imp (fun hr => hr.mono h) (fun ha => ha.mono h),?_⟩
  intro x hx
  by_cases hr : J.Unavoidable s x E
  · exact ⟨_,Subset.rfl,hx,.inl hr⟩
  · unfold Unavoidable at hr
    push Not at hr
    obtain ⟨y,hy,hp,hd⟩ := hr
    exact ⟨_,hy,hp,.inr hd⟩

theorem DenseThin.and {D D' : Set ℕ → Prop} (h : J.DenseThin D) (h' : J.DenseThin D') :
    J.DenseThin (fun x => D x ∧ D' x) := by
  refine ⟨fun _ _ hm ⟨ha,hb⟩ => ⟨h.1 hm ha,h'.1 hm hb⟩,fun _ hx => ?_⟩
  obtain ⟨y,hy,hp,hd⟩ := h.2 hx
  obtain ⟨z,hz,hq,he⟩ := h'.2 hp
  exact ⟨_,hz.trans hy,hq,h.1 hz hd,he⟩

theorem CompletelyRamsey.dense (h : J.CompletelyRamsey E) (a : Finset ℕ) :
    J.DenseThin (fun x => Decides a x E) :=
  ⟨fun _ _ hm hd => hd.mono hm,fun _ => h a _⟩

theorem Prefix.recover (h : Prefix s x) : (↑s : Set ℕ) ∪ after x s = x := by
  refine Subset.antisymm (union_subset h.1 (fun _ hi => hi.1)) ?_
  exact fun i hi => or_iff_not_imp_left.mpr fun hn => ⟨hi,fun j hj => h.2 j hj i hi hn⟩

theorem Prefix.extend (h : Prefix s x) (ht : Prefix t (after x s)) :
    Prefix (s ∪ t) x := by
  refine ⟨?_,fun i hi j hj hn => ?_⟩
  · rw [Finset.coe_union]
    exact union_subset h.1 (fun _ hi => (ht.1 hi).1)
  · simp only [Finset.mem_union,not_or] at hn
    rcases Finset.mem_union.mp hi with hi | hi
    · exact h.2 _ hi _ hj hn.1
    · exact ht.2 _ hi _ ⟨hj,fun k hk => h.2 k hk _ hj hn.1⟩ hn.2

theorem infinite_after (hx : x.Infinite) (s : Finset ℕ) : (after x s).Infinite := by
  apply (hx.diff (finite_Iic (s.sup id))).mono
  rintro j ⟨hj,hn⟩
  exact ⟨hj,fun i hi => lt_of_le_of_lt (Finset.le_sup (f := id) hi) (lt_of_not_ge hn)⟩

theorem prefix_beyond (hx : x.Infinite) (n : ℕ) : ∃ s, Prefix s x ∧ n ≤ s.sup id := by
  classical
  obtain ⟨k,hk,hn⟩ := hx.exists_gt n
  let s := (Finset.range (k+1)).filter (· ∈ x)
  refine ⟨s,⟨fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩,
    hn.le.trans (Finset.le_sup (f := id) (show k ∈ s by simp [s,hk]))⟩
  intro i hi j hj hn'
  exact lt_of_not_ge fun hji => hn' (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_le_of_lt hji
      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)),hj⟩)

/-- Finite prefix of a Baire-space real. -/
def word (b : ℕ → ℕ) (n : ℕ) := List.ofFn fun i : Fin n => b i

@[simp] theorem word_zero (b : ℕ → ℕ) : word b 0 = [] := by simp [word]

theorem word_succ (b : ℕ → ℕ) (n : ℕ) :
    word b (n+1) = word b n ++ [b n] := by
  rw [word,List.ofFn_succ',List.concat_eq_append]
  rfl

/-- The Souslin operation, including the root label. No monotonicity of
the scheme is assumed. -/
def souslin (C : List ℕ → Set (Set ℕ)) : Set (Set ℕ) :=
  {x | ∃ b : ℕ → ℕ, ∀ n, x ∈ C (word b n)}

private def projection (C : List ℕ → Set (Set ℕ)) (v : List ℕ) : Set (Set ℕ) :=
  {x | ∃ b : ℕ → ℕ, ∀ n, x ∈ C (v ++ word b n)}

variable {C : List ℕ → Set (Set ℕ)} {v : List ℕ} {a : Finset ℕ}

private theorem projection_sub : projection C v ⊆ C v := by
  rintro z ⟨b,hb⟩
  simpa using hb 0

private theorem projection_child (hz : x ∈ projection C v) :
    ∃ k, x ∈ projection C (v ++ [k]) := by
  obtain ⟨b,hb⟩ := hz
  refine ⟨b 0,fun n => b (n+1),fun n => ?_⟩
  have he : word b (n+1) = b 0 :: word (fun j => b (j+1)) n := List.ofFn_succ
  simpa [he] using hb (n+1)

private def node (n : ℕ) : List ℕ := (Encodable.decode n).getD []

@[simp] private theorem node_code (v : List ℕ) :
    node (Encodable.encode v) = v := by simp [node]

private def Live (J : SetIdeal ℕ) (C : List ℕ → Set (Set ℕ)) (a : Finset ℕ)
    (x : Set ℕ) (s : Finset ℕ) (v : List ℕ) : Prop :=
  ↑s ⊆ x ∧ Encodable.encode v ≤ s.sup id ∧
    J.Unavoidable (a ∪ s) (after x s) (projection C v)

private def Prepared (J : SetIdeal ℕ) (C : List ℕ → Set (Set ℕ)) (a : Finset ℕ)
    (x : Set ℕ) : Prop :=
  ∀ (s : Finset ℕ) (v : List ℕ), ↑s ⊆ x → Encodable.encode v ≤ s.sup id →
    (J.Unavoidable (a ∪ s) (after x s) (projection C v) ∨
      Forces (a ∪ s) (after x s) (projection C v)ᶜ) ∧
      Decides (a ∪ s) (after x s) (C v)

private theorem prepare (hh : J.Happy) (hx : J.Positive x)
    (hC : ∀ v, J.CompletelyRamsey (C v)) (a : Finset ℕ) :
    ∃ y ⊆ x, J.Positive y ∧ Prepared J C a y := by
  obtain ⟨y,hy,hp,hd⟩ := hh.fusion hx (fun s i =>
    (dense_unavoidable J (a ∪ s) (projection C (node i))).and ((hC (node i)).dense (a ∪ s)))
  exact ⟨_,hy,hp,fun s v hs hv => by simpa only [node_code] using hd s hs _ hv⟩

private theorem Live.forces (hl : Live J C a x s v) (hh : J.Happy)
    (hx : J.Positive x) (hp : Prepared J C a x) :
    Forces (a ∪ s) (after x s) (C v) := by
  apply (hp s v hl.1 hl.2.1).2.resolve_right
  intro hn
  obtain ⟨z,hz,hf,hm⟩ := hl.2.2 _ Subset.rfl (hx.after hh.1 s)
  exact hn _ hz hf (projection_sub hm)

private theorem child_exists (hp : Prepared J C a x) (hl : Live J C a x s v)
    (hy : y ⊆ after x s) (hq : J.Positive y) :
    ∃ t : Finset ℕ, ↑t ⊆ y ∧ ∃ k, Live J C a x (s ∪ t) (v ++ [k]) := by
  obtain ⟨z,hz,hf,hm⟩ := hl.2.2 _ hy hq
  obtain ⟨k,hk⟩ := projection_child hm
  obtain ⟨t,ht,hn⟩ := prefix_beyond hf (Encodable.encode (v ++ [k]))
  have hs : (↑(s ∪ t) : Set ℕ) ⊆ x := by
    rw [Finset.coe_union]
    exact union_subset hl.1 (fun _ h => (hy (hz (ht.1 h))).1)
  have hc : Encodable.encode (v ++ [k]) ≤ (s ∪ t).sup id :=
    hn.trans (Finset.sup_mono Finset.subset_union_right)
  refine ⟨t,ht.1.trans hz,k,hs,hc,(hp _ _ hs hc).1.resolve_right ?_⟩
  intro bad
  have hsub : after z t ⊆ after x (s ∪ t) := by
    intro i hi
    have hi' := hy (hz hi.1)
    refine ⟨hi'.1,fun j hj => ?_⟩
    exact (Finset.mem_union.mp hj).elim (hi'.2 j) (hi.2 j)
  apply bad _ hsub (infinite_after hf t)
  rw [← Finset.union_assoc, Finset.coe_union, union_assoc, ht.recover]
  exact hk

/-- On the next fusion round each actual branch, even when small for the ideal,
must reach a live child at a finite prefix. -/
private def Expansion (J : SetIdeal ℕ) (C : List ℕ → Set (Set ℕ)) (a : Finset ℕ)
    (x : Set ℕ) (s : Finset ℕ) (v : List ℕ) (y : Set ℕ) : Prop :=
  Live J C a x s v → ∀ z ⊆ y, z ⊆ after x s → z.Infinite →
    ∃ t, Prefix t z ∧ ∃ k, Live J C a x (s ∪ t) (v ++ [k])

private theorem expand_dense (hh : J.Happy) (hp : Prepared J C a x)
    (s : Finset ℕ) (v : List ℕ) : J.DenseThin (Expansion J C a x s v) := by
  refine ⟨fun _ _ h he hl z hz => he hl z (hz.trans h),?_⟩
  intro y hy
  by_cases hl : Live J C a x s v
  · by_cases h : J.Positive (y ∩ after x s)
    · let R := {t : Finset ℕ | ∃ k, Live J C a x (s ∪ t) (v ++ [k])}
      obtain ⟨z,hz,hq,hr⟩ := hh.galvin h R
      refine ⟨_,hz.trans inter_subset_left,hq,?_⟩
      rcases hr with hb | hg
      · obtain ⟨t,ht,he⟩ := child_exists hp hl (hz.trans inter_subset_right) hq
        exact (hb _ ht he).elim
      · exact fun _ _ hu _ => hg _ hu
    · have hs : J.Small (· ∈ ((y ∩ after x s) : Set ℕ)) := not_not.mp h
      refine ⟨_,diff_subset,hy.minus hs,fun _ w hw hw' hf => ?_⟩
      obtain ⟨n,hn⟩ := hf.nonempty
      exact ((hw hn).2 ⟨(hw hn).1,hw' hn⟩).elim
  · exact ⟨_,Subset.rfl,hy,fun h => (hl h).elim⟩

private theorem branch {z : Set ℕ} (hh : J.Happy) (hx : J.Positive x)
    (hp : Prepared J C a x) (hy : y ⊆ x)
    (hg : ∀ s : Finset ℕ, ↑s ⊆ y → ∀ i ≤ s.sup id,
      Expansion J C a x s (node i) (after y s))
    (hl : Live J C a x ∅ []) (hz : z ⊆ y) (hf : z.Infinite) :
    ↑a ∪ z ∈ souslin C := by
  let State := {p : Finset ℕ × List ℕ // Prefix p.1 z ∧ Live J C a x p.1 p.2}
  let start : State := ⟨(∅,[]),by simp [Prefix],hl⟩
  have step (p : State) : ∃ k, ∃ q : State, q.val.2 = p.val.2 ++ [k] := by
    obtain ⟨⟨s,v⟩,hs,hv⟩ := p
    have he : Expansion J C a x s v (after y s) := by
      simpa only [node_code] using hg s (hs.1.trans hz) _ hv.2.1
    obtain ⟨t,ht,k,hk⟩ := he hv (after z s)
      (fun _ hi => ⟨hz hi.1,hi.2⟩) (fun _ hi => ⟨hy (hz hi.1),hi.2⟩) (infinite_after hf s)
    exact ⟨k,⟨(s ∪ t,v ++ [k]),hs.extend ht,hk⟩,rfl⟩
  choose f next he using step
  let q (n : ℕ) : State := Nat.rec start (fun _ => next) n
  let b (n : ℕ) := f (q n)
  have eq (n : ℕ) : word b n = (q n).val.2 := by
    induction n with
    | zero => rw [word_zero]; rfl
    | succ n ih => rw [word_succ,ih]; exact (he (q n)).symm
  refine ⟨b,fun n => ?_⟩
  rw [eq]
  let s := (q n).val.1
  have hs : Prefix s z := (q n).property.1
  have hm := (q n).property.2.forces hh hx hp (after z s)
    (fun _ hi => ⟨hy (hz hi.1),hi.2⟩) (infinite_after hf s)
  rw [Finset.coe_union,union_assoc,hs.recover] at hm
  exact hm

/-- Closure under the Souslin operation. The two fusions are separate:
a decision only on positive sets does not settle small branches. -/
theorem Happy.ramsey_souslin (hh : J.Happy) (hC : ∀ v, J.CompletelyRamsey (C v)) :
    J.CompletelyRamsey (SetIdeal.souslin C) := by
  intro a x hx
  obtain ⟨y,hy,hp,hd⟩ := prepare hh hx hC a
  have hs : (↑(∅ : Finset ℕ) : Set ℕ) ⊆ y := by simp
  have hc : Encodable.encode ([] : List ℕ) ≤ (∅ : Finset ℕ).sup id := le_rfl
  rcases (hd ∅ [] hs hc).1 with hl | hn
  · obtain ⟨w,hw,hq,hg⟩ := hh.fusion hp (fun s i => expand_dense hh hd s (node i))
    exact ⟨_,hw.trans hy,hq,.inl (fun _ => branch hh hp hd hw hg ⟨hs,hc,hl⟩)⟩
  · rw [Finset.union_empty,after_empty] at hn
    exact ⟨_,hy,hp,.inr hn⟩

theorem CompletelyRamsey.univ (J : SetIdeal ℕ) : J.CompletelyRamsey Set.univ :=
  fun _ x hx => ⟨x,Subset.rfl,hx,.inl (fun _ _ _ => trivial)⟩

theorem Happy.ramsey_iUnion (hh : J.Happy) {B : ℕ → Set (Set ℕ)}
    (hB : ∀ n, J.CompletelyRamsey (B n)) : J.CompletelyRamsey (⋃ n, B n) := by
  let C : List ℕ → Set (Set ℕ) := fun v => match v with
    | [] => univ
    | k :: _ => B k
  have eq : (⋃ n, B n) = souslin C := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz
      refine ⟨fun _ => k,fun n => ?_⟩
      cases n with
      | zero => rw [word_zero]; exact mem_univ _
      | succ n => rw [word,List.ofFn_succ]; exact hk
    · rintro ⟨b,hb⟩
      have h := hb 1
      rw [word,List.ofFn_succ] at h
      exact mem_iUnion.mpr ⟨b 0,h⟩
  rw [eq]
  apply hh.ramsey_souslin
  rintro (_ | ⟨k,_⟩)
  · exact CompletelyRamsey.univ J
  · exact hB k

end SetIdeal
end InfinitaryCombinatorics

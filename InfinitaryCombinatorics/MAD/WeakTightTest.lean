import InfinitaryCombinatorics.MAD.WeakTightIdeal

/-!
# Testing weak tightness with a single Katětov obstruction

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Lemma 27.
We do not need to thin the failed test to a partition. A simultaneous
injective selector for all the internal rows suffices. Finite traces
are handled by an orthogonal tail, so an infinite AD input suffices
instead of assuming maximality.
-/

namespace InfinitaryCombinatorics
open Set SetIdeal

namespace SetIdeal
variable {X Y : Type} {I : SetIdeal X} {J : SetIdeal Y}

/-- The ideal formulation uses a single small set for infinitely
many rows, with infinite intersections on those rows. -/
def WeakTightIdeal (I : SetIdeal X) : Prop :=
  ∀ S : ℕ → Set X, (∀ n, Positive I (S n)) →
    ∃ b : Set X, I.Small (· ∈ b) ∧ {n | (S n ∩ b).Infinite}.Infinite

theorem WeakTightIdeal.of_katetov (h : WeakTightIdeal I) (hk : Katetov I J) :
    WeakTightIdeal J := by
  obtain ⟨f,hf⟩ := hk
  intro S hs
  obtain ⟨b,hb,inf⟩ := h (fun n => f '' S n) fun n => katetovMap_iff_image.mp hf (S n) (hs n)
  refine ⟨f ⁻¹' b,hf b hb,?_⟩
  apply inf.mono
  intro n hn fin
  apply hn
  apply (fin.image f).subset
  rintro _ ⟨⟨x,hx,rfl⟩,mem⟩
  exact ⟨x,⟨hx,mem⟩,rfl⟩

theorem wt_not_weakTight : ¬ WeakTightIdeal wtIdeal := by
  intro h
  obtain ⟨b,hb,hi⟩ := h wtColumn wt_column_positive
  apply hi
  apply ((wt_small _).mp hb).2.subset
  intro n hn hf
  apply hn
  apply (hf.image (Prod.mk n)).subset
  rintro ⟨i,t⟩ ⟨(e : i = n),ht⟩
  subst i
  exact ⟨t,ht,rfl⟩

theorem WeakTightIdeal.not_wt (h : WeakTightIdeal I) : ¬ Katetov I wtIdeal :=
  fun hk => wt_not_weakTight (h.of_katetov hk)

end SetIdeal

namespace MADTheory
variable {A : Set (Set ℕ)}

theorem weaklyTight_ideal (ha : R0.AlmostDisjoint A) :
    WeaklyTight A ↔ WeakTightIdeal (generatedIdeal A) := ⟨fun h => h.2, fun h => ⟨ha,h⟩⟩

/-- Internal rows of one column. When only finitely many old members
have infinite trace, the tail outside them suffices for every row. -/
theorem wt_rows (ha : ADFamily A) {s : Set ℕ} (hs : ¬ InIdeal A s) :
    ∃ R : ℕ → Set ℕ, (∀ i, R i ⊆ s ∧ (R i).Infinite) ∧
      ∀ b, InIdeal A b → {i | (R i ∩ b).Infinite}.Finite := by
  by_cases inf : (traces A s).Infinite
  · let f := inf.natEmbedding _
    have inj : Function.Injective (fun i => (f i).val) :=
      Subtype.val_injective.comp f.injective
    refine ⟨fun i => s ∩ (f i).val,fun i => ⟨inter_subset_left,(f i).property.2⟩,
      fun b hb => ?_⟩
    apply ((ideal_traces_finite ha hb).preimage inj.injOn).subset
    intro i hi
    exact ⟨(f i).property.1,by apply hi.mono; exact (fun _ h => ⟨h.2,h.1.2⟩)⟩
  let t := s \ ⋃ a ∈ traces A s, a
  have ht : t.Infinite := fun fin => hs ⟨_,not_infinite.mp inf,fun _ h => h.1,fin⟩
  have ho : t ∈ Orthogonal A := by
    intro a ha'
    apply not_infinite.mp
    intro hit
    have mem : a ∈ traces A s := ⟨ha',by apply hit.mono; exact (fun _ h => ⟨h.1.1,h.2⟩)⟩
    obtain ⟨i,hi⟩ := hit.nonempty
    exact hi.1.2 (mem_iUnion₂.mpr ⟨a,mem,hi.2⟩)
  exact ⟨fun _ => t,fun _ => ⟨diff_subset,ht⟩,fun b hb =>
    finite_empty.subset fun _ h => h (orthogonal_generated_iff.mpr ho b hb)⟩

/-- All rows can be handled injectively even when their supports overlap. -/
theorem wt_injection (R : ℕ → ℕ → Set ℕ) (h : ∀ n i, (R n i).Infinite) :
    ∃ f : ℕ × ℕ × ℕ → ℕ, Function.Injective f ∧ ∀ p, f p ∈ R p.1 p.2.1 := by
  let e := Denumerable.eqv (ℕ × ℕ × ℕ)
  let X (k : ℕ) := R (e.symm k).1 (e.symm k).2.1
  have inf (k : ℕ) : (X k).Infinite := h _ _
  choose next hn hg using fun k j => (inf k).exists_gt j
  let f : ℕ → ℕ := Nat.rec (next 0 0) (fun i j => next (i+1) j)
  have sm : StrictMono f := strictMono_nat_of_lt_succ (fun i => hg (i+1) (f i))
  have mem (i : ℕ) : f i ∈ X i := by
    cases i with
    | zero => exact hn 0 0
    | succ i => exact hn _ (f i)
  exact ⟨f ∘ e,sm.injective.comp e.injective,fun p => by simpa [X] using mem (e p)⟩

/-- Strengthen Lemma 27 to a copy embedding. The bijection may be
changed on a single infinite WT-small horizontal row. -/
theorem copy_wt_of_not_weaklyTight (ha : R0.AlmostDisjoint A) (h : ¬ WeaklyTight A) :
    CopyBelow (generatedIdeal A) wtIdeal := by
  have bad := mt (weaklyTight_ideal ha).mpr h
  unfold WeakTightIdeal at bad
  push Not at bad
  obtain ⟨S,hs,avoid⟩ := bad
  choose R hr cut using fun n => wt_rows ha.2 (hs n)
  obtain ⟨f,inj,hf⟩ := wt_injection R (fun n i => (hr n i).2)
  have red : KatetovMap (generatedIdeal A) wtIdeal f := by
    intro b hb
    apply (wt_small _).mpr
    constructor
    · intro n
      apply (cut n b hb).subset
      intro i hi fin
      have key : Function.Injective (fun j => f (n,i,j)) :=
        fun _ _ he => congrArg (fun p => p.2.2) (inj he)
      apply hi
      apply (fin.preimage key.injOn).subset
      exact fun j hj => ⟨hf (n,i,j),hj⟩
    apply (avoid b hb).subset
    intro n hn fin
    have key : Function.Injective (fun t => f (n,t)) :=
      fun _ _ he => congrArg Prod.snd (inj he)
    apply hn
    apply (fin.preimage key.injOn).subset
    exact fun t ht => ⟨(hr n t.1).1 (hf (n,t)),ht⟩
  exact red.copyBelow inj wt_horizontal_small wt_horizontal_infinite

theorem weaklyTight_iff_not_wt (ha : R0.AlmostDisjoint A) :
    WeaklyTight A ↔ ¬ Katetov (generatedIdeal A) wtIdeal :=
  ⟨fun h => ((weaklyTight_ideal ha).mp h).not_wt,
   fun h => by_contra fun hn => h (copy_wt_of_not_weaklyTight ha hn).kb.katetov⟩

theorem wt_orders (ha : R0.AlmostDisjoint A) :
    (Katetov (generatedIdeal A) wtIdeal ↔ KatetovBlass (generatedIdeal A) wtIdeal) ∧
    (KatetovBlass (generatedIdeal A) wtIdeal ↔ CopyBelow (generatedIdeal A) wtIdeal) := by
  have h (k : Katetov (generatedIdeal A) wtIdeal) :=
    copy_wt_of_not_weaklyTight ha (fun hw => (weaklyTight_iff_not_wt ha).mp hw k)
  exact ⟨⟨fun k => (h k).kb,KatetovBlass.katetov⟩,⟨fun k => h k.katetov,CopyBelow.kb⟩⟩

end MADTheory
end InfinitaryCombinatorics

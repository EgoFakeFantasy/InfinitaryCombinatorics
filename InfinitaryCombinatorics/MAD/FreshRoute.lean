import InfinitaryCombinatorics.MAD.ColumnSplitting

/-! Fresh initial segments for single positives and whole columns.
The common engine takes an actual ideal. For a row ideal, small errors may
affect the entire contents of finitely many rows. -/
namespace InfinitaryCombinatorics.MADTheory.WeakTower
open Set Cardinal Invariants SetIdeal

/-- An initial segment of the binary splitting tree, canonically zero-padded. -/
structure Word where
  stop : SIndex
  bit : SIndex → Bool
  pad : ∀ i, stop ≤ i → bit i = false

def Compatible (w u : Word) : Prop :=
  ∀ i, i < w.stop → i < u.stop → w.bit i = u.bit i

def Fresh (L : Set Word) (w : Word) : Prop :=
  ∀ l ∈ L, Compatible l w → l.stop < w.stop

def Follows (X : SIndex → Set ℕ) (w : Word) (z : Set ℕ) : Prop :=
  ∀ i < w.stop, AlmostSubset z (side (X i) (w.bit i))

variable {X : SIndex → Set ℕ} {w l r : Word} {L K : Set Word} {s t : Set ℕ}

theorem Fresh.mono (h : Fresh L w) (hs : K ⊆ L) : Fresh K w :=
  fun l hl => h l (hs hl)

theorem Fresh.notMem (h : Fresh L w) : w ∉ L :=
  fun hw => (lt_irrefl w.stop) (h w hw (fun _ _ _ => rfl))

theorem same_at (hl : Compatible l w) (hr : Compatible r w) (hn : l.stop < w.stop)
    (he : l.stop = r.stop) : l = r := by
  have hb : l.bit = r.bit := by
    funext i
    rcases lt_or_ge i l.stop with hi | hi
    · exact (hl i hi (hi.trans hn)).trans (hr i (he ▸ hi) (hi.trans hn)).symm
    exact (l.pad i hi).trans (r.pad i (he ▸ hi)).symm
  cases l
  cases r
  congr

theorem Follows.mono (h : Follows X w s) (ht : t ⊆ s) : Follows X w t :=
  fun i hi => (almostSubset_of_subset ht).trans (h i hi)

theorem Follows.compatible (h : Follows X l s) (k : Follows X w s) (hs : s.Infinite) :
    Compatible l w := by
  intro i hi hj
  by_contra hn
  have he : w.bit i = !(l.bit i) := by
    revert hn
    cases w.bit i <;> cases l.bit i <;> simp
  have hw := k i hj
  rw [he,side_flip] at hw
  exact hs (((h i hi).union hw).subset fun _ hx =>
    or_iff_not_imp_left.mpr fun hn' => ⟨hx,fun h' => hn' ⟨hx,h'⟩⟩)

/-- Each old label can cover at most one of the continuum many paths; choose a path not followed past all its cuts by any old label. -/
theorem fresh_route (J : SetIdeal ℕ) (hs : Positive J s)
    (split : ∀ u, Positive J u → ∃ i, ∀ v, Positive J (u ∩ side (X i) v))
    (hc : #L < 𝔠) :
    ∃ (w : Word) (Q : ℕ → Set ℕ), Q 0 = s ∧ Antitone Q ∧ (∀ n, Positive J (Q n)) ∧
      (∀ i < w.stop, ∃ n, J.Small (· ∈ (Q n \ side (X i) (w.bit i) : Set ℕ))) ∧ Fresh L w := by
  classical
  let Y := {u : Set ℕ // Positive J u}
  let good (u : Y) (i : SIndex) := ∀ v, Positive J (u.val ∩ side (X i) v)
  have ex (u : Y) : ∃ i, good u i ∧ ∀ j, j < i → ¬ good u j := by
    obtain ⟨i,hi⟩ := split _ u.property
    obtain ⟨j,hj,hm⟩ := wellFounded_lt.has_min {j | good u j} ⟨i,hi⟩
    exact ⟨j,hj,fun k hk he => hm k he hk⟩
  choose cut hcut hmin using ex
  let next (u : Y) (v : Bool) : Y := ⟨u.val ∩ side (X (cut u)) v,hcut u v⟩
  let q (f : ℕ → Bool) : ℕ → Y := Nat.rec ⟨s,hs⟩ (fun n u => next u (f n))
  let Q (f n) := (q f n).val
  let d (f n) := cut (q f n)
  have eq (f n) : Q f (n+1) = Q f n ∩ side (X (d f n)) (f n) := rfl
  let reads (u : Word) (f : ℕ → Bool) := ∀ n, d f n < u.stop ∧ u.bit (d f n) = f n
  have unique (u f g) (h : reads u f) (k : reads u g) : f = g := by
    have step (n) (he : q f n = q g n) : f n = g n :=
      (h n).2.symm.trans ((congrArg u.bit (congrArg cut he)).trans (k n).2)
    funext n
    apply step
    induction n with
    | zero => rfl
    | succ n ih =>
      change next (q f n) (f n) = next (q g n) (g n)
      rw [step n ih,ih]
  have free : ∃ f, ∀ u ∈ L, ¬ reads u f := by
    by_contra! hn
    choose u hm h using hn
    have inj : Function.Injective (fun f => (⟨u f,hm f⟩ : L)) := by
      intro f g e
      have he : u f = u g := congrArg Subtype.val e
      exact unique _ f g (h f) (he.symm ▸ h g)
    apply hc.not_ge
    simpa only [mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0] using mk_le_of_injective inj
  obtain ⟨f,hf⟩ := free
  have hQ : Antitone (Q f) := antitone_nat_of_succ_le (fun n => inter_subset_left)
  obtain ⟨z,hz⟩ := split_index_bound (d f)
  obtain ⟨b,hb,least⟩ := wellFounded_lt.has_min {i | ∀ n, d f n < i} ⟨z,hz⟩
  change ∀ n, d f n < b at hb
  have choice (i : SIndex) : ∃ v, (b ≤ i → v = false) ∧
      (i < b → ∃ n, J.Small (· ∈ (Q f n \ side (X i) v : Set ℕ))) := by
    rcases lt_or_ge i b with hi | hi
    · have he : ∃ n, i ≤ d f n := by
        by_contra! hn
        exact least i hn hi
      obtain ⟨n,hn⟩ := he
      rcases hn.eq_or_lt with h | h
      · subst i
        refine ⟨f n,fun e => (hi.not_ge e).elim,fun _ => ⟨n+1,?_⟩⟩
        rw [eq]
        exact J.subset_small J.empty_small (fun _ hx => (hx.2 hx.1.2).elim)
      have fail : ¬ ∀ v, Positive J (Q f n ∩ side (X i) v) := hmin (q f n) i h
      obtain ⟨v,hv⟩ := not_forall.mp fail
      refine ⟨!v,fun e => (hi.not_ge e).elim,fun _ => ⟨n,?_⟩⟩
      rw [side_flip,diff_compl]
      exact not_not.mp hv
    exact ⟨false,fun _ => rfl,fun h => (h.not_ge hi).elim⟩
  choose bit pad small using choice
  let w : Word := ⟨b,bit,pad⟩
  refine ⟨w,Q f,rfl,hQ,fun n => (q f n).property,small,fun u hu h => ?_⟩
  by_contra! he
  apply hf u hu
  intro n
  have hn := (hb n).trans_le he
  refine ⟨hn,(h _ hn (hb n)).trans ?_⟩
  change bit (d f n) = f n
  by_contra hne
  have hv : bit (d f n) = !(f n) := by
    revert hne
    cases bit (d f n) <;> cases f n <;> simp
  obtain ⟨m,hm⟩ := small _ (hb n)
  rw [hv,side_flip,diff_compl] at hm
  apply (q f (max m (n+1))).property
  apply J.subset_small hm
  intro x hx
  have hs' := hQ (le_max_right m (n+1)) hx
  rw [eq] at hs'
  exact ⟨hQ (le_max_left m (n+1)) hx,hs'.2⟩

end InfinitaryCombinatorics.MADTheory.WeakTower

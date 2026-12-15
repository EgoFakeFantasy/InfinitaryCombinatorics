import InfinitaryCombinatorics.MAD.MillerChart

/-!
# The Miller splitting-color dichotomy

Guzmán, *There is a ⁺-Ramsey MAD family*, Corollary 18 (the
decision underlying Lemma 17). Instead of invoking determinacy,
prune unsuccessful addresses simultaneously by a single threshold
on each finite word. There is no assumption about the size of 𝔟.
-/
namespace InfinitaryCombinatorics.MADTheory.PlusRamsey.Chart
open Set Cardinal Invariants Forcing.MadMiller

variable {p : Chart} {a b : Set ℕ} {s : List ℕ}

/-- A threshold for each split. The comparison is in the local
enumeration of directions, not on the number of the tree level. -/
def Captures (p : Chart) (a : Set ℕ) (H : List ℕ → ℕ) : Prop :=
  ∀ x, ∃ N : ℕ, ∀ n ≥ N, p.labels x n ∈ a → x n ≤ H (path x n)

def Small (p : Chart) (a : Set ℕ) : Prop := ∃ H, Captures p a H

theorem Captures.union {H K : List ℕ → ℕ}
    (h : p.Captures a H) (g : p.Captures b K) :
    p.Captures (a ∪ b) (fun s => max (H s) (K s)) := by
  intro x
  obtain ⟨m,hm⟩ := h x
  obtain ⟨n,hn⟩ := g x
  refine ⟨max m n,fun i l hi => ?_⟩
  exact hi.elim (fun t => (hm i ((le_max_left _ _).trans l) t).trans (le_max_left _ _))
    (fun t => (hn i ((le_max_right _ _).trans l) t).trans (le_max_right _ _))

theorem Thin.small (h : p.Thin a) : p.Small (· ∈ a) := by
  choose H b using fun s => (h s).bddAbove
  exact ⟨H,fun _ => ⟨0,fun _ _ m => b _ m⟩⟩

/-- The intrinsic split values may be used in place of their address
indices, since both cuts have finite preimages. -/
theorem small_iff_values : p.Small (· ∈ a) ↔ ∃ H : List ℕ → ℕ,
    ∀ x, ∃ N : ℕ, ∀ n ≥ N, p.labels x n ∈ a → p.labels x n ≤ H (path x n) := by
  constructor
  · rintro ⟨h,l⟩
    choose H b using fun s => ((finite_le_nat (h s)).image (p.dir s)).bddAbove
    refine ⟨H,fun x => ?_⟩
    obtain ⟨N,HN⟩ := l x
    exact ⟨N,fun n i e => b _ (mem_image_of_mem _ (HN n i e))⟩
  rintro ⟨h,l⟩
  choose H b using fun s => ((finite_le_nat (h s)).preimage (p.inj s).injOn).bddAbove
  refine ⟨H,fun x => ?_⟩
  obtain ⟨N,HN⟩ := l x
  exact ⟨N,fun n i e => b _ (HN n i e)⟩

private def Live (p : Chart) (a : Set ℕ) (s : List ℕ) : Prop :=
  ∀ H : List ℕ → ℕ, ∃ x, path x s.length = s ∧
    ∀ N, ∃ n ≥ N, p.labels x n ∈ a ∧ H (path x n) < x n

private theorem prune (p : Chart) (a : Set ℕ) :
    ∃ H : List ℕ → ℕ, ∀ x,
      (∀ N, ∃ n ≥ N, p.labels x n ∈ a ∧ H (path x n) < x n) →
      ∀ n, Live p a (path x n) := by
  classical
  have choice (t : List ℕ) : ∃ h : List ℕ → ℕ, ¬ Live p a t →
      ∀ x, path x t.length = t → ∃ N : ℕ, ∀ n ≥ N, p.labels x n ∈ a → x n ≤ h (path x n) := by
    by_cases g : Live p a t
    · exact ⟨fun _ => 0,fun h => (h g).elim⟩
    have f := g
    unfold Live at f
    push Not at f
    exact ⟨f.choose,fun _ => f.choose_spec⟩
  choose h b using choice
  choose H c using fun t : List ℕ =>
    (t.tails.toFinset.finite_toSet.image (fun s => h s t)).bddAbove
  refine ⟨H,fun x win m => ?_⟩
  by_contra bad
  obtain ⟨n,hn⟩ := b (path x m) bad x (by rw [path_length])
  obtain ⟨i,hi,mem,lt⟩ := win (max m n)
  have sub : path x m <:+ path x i := path_mono _ ((le_max_left _ _).trans hi)
  exact lt.not_ge ((hn i ((le_max_right _ _).trans hi) mem).trans
    (c _ (mem_image_of_mem _ (List.mem_toFinset.mpr ((List.mem_tails _ _).mpr sub)))))

private theorem Live.split (h : Live p a s) :
    ∃ t, s <:+ t ∧ {i | p.dir t i ∈ a ∧ Live p a (i :: t)}.Infinite := by
  classical
  by_contra! fin
  have bnd (t : List ℕ) :
      ∃ m : ℕ, s <:+ t → ∀ i, p.dir t i ∈ a → Live p a (i :: t) → i ≤ m := by
    by_cases l : s <:+ t
    · obtain ⟨m,hm⟩ := (fin t l).bddAbove
      exact ⟨m,fun _ _ e g => hm ⟨e,g⟩⟩
    exact ⟨0,fun e => (l e).elim⟩
  choose b hb using bnd
  obtain ⟨H,keep⟩ := prune p a
  obtain ⟨x,e,g⟩ := h fun t => max (H t) (b t)
  have live := keep x fun N => by
    obtain ⟨n,l,m,k⟩ := g N
    exact ⟨n,l,m,(le_max_left _ _).trans_lt k⟩
  obtain ⟨n,l,m,k⟩ := g s.length
  have pre := path_mono x l
  rw [e] at pre
  exact ((le_max_right _ _).trans_lt k).not_ge (hb _ pre _ m (live (n+1)))

private theorem of_live (h : Live p a []) : Can p a := by
  let U := {s : List ℕ // Live p a s}
  choose t ht hi using fun s : U => Live.split s.property
  let d (s : U) := (hi s).natEmbedding _
  let r : List ℕ → U := List.rec (motive := fun _ => U) ⟨[],h⟩
    (fun i _ s => ⟨(d s i).val :: t s,(d s i).property.2⟩)
  let f : Chart := ⟨t ∘ r,fun s i => (d (r s) i).val,
    fun s => Subtype.val_injective.comp (d (r s)).injective,fun s i => ht (r (i :: s))⟩
  exact ⟨p.comp f,⟨f,rfl⟩,fun s i => (d (r s) i).property.1⟩

/-- Follow directions strictly above a prescribed barrier. -/
theorem escape (p : Chart) (H : List ℕ → ℕ) :
    ∃ x, ∀ n, H (path x n) < p.labels x n := by
  have ex (s) : ∃ i, H s < p.dir s i := by
    obtain ⟨j,⟨i,rfl⟩,h⟩ := (infinite_range_of_injective (p.inj s)).exists_gt (H s)
    exact ⟨i,h⟩
  choose k hk using ex
  let w : ℕ → List ℕ := Nat.rec (motive := fun _ => List ℕ) [] (fun _ t => k t :: t)
  let x := k ∘ w
  have eq (n) : path x n = w n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [path,ih]; rfl
  exact ⟨x,fun n => by rw [labels,eq]; exact hk _⟩

/-- Guzmán's dichotomy on the displayed splitting skeleton. -/
theorem not_can_iff : ¬ Can p a ↔ Small p a := by
  constructor
  · intro h
    have fail := mt (of_live (p := p) (a := a)) h
    unfold Live at fail
    push Not at fail
    obtain ⟨b,hb⟩ := fail
    exact ⟨b,fun x => hb x rfl⟩
  rintro ⟨H,b⟩ ⟨_,⟨q,rfl⟩,u⟩
  obtain ⟨x,hx⟩ := q.escape (H ∘ q.node)
  obtain ⟨y,hy⟩ := q.path_through x
  obtain ⟨N,hN⟩ := b y
  let n := (q.node (path x N)).length
  have l : N ≤ n := (path_length x N).ge.trans (grows q.sep _)
  have e : y n = q.labels x N := direction hy
  have g : p.labels y n ∈ a := by
    rw [labels,e,show path y n = _ from hy N]
    exact u _ _
  have t := hN n l g
  rw [e,show path y n = _ from hy N] at t
  exact (hx N).not_ge t

theorem can_iff : Can p a ↔ ¬ Small p a := not_iff_not.mp (not_can_iff.trans not_not.symm)

end InfinitaryCombinatorics.MADTheory.PlusRamsey.Chart

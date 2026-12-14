import InfinitaryCombinatorics.MAD.FreshAddress

/-!
# The first exit of an old tag

An older tag can end while still agreeing with the current
address. Such an end is counted as an exit in its own right.
-/
namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants

def UniqueEnds (H : Set Tag) : Prop :=
  ∀ t ∈ H, ∀ u ∈ H, t.stop = u.stop → Agree t.path u.path t.stop → t = u

structure Sound (σ : Scheme) (A : Set (Set ℕ)) (H : Set Tag) : Prop where
  ad : ADFamily A
  mem : ∀ t ∈ H, t.carrier ∈ A
  inj : Set.InjOn Tag.carrier H
  unique : UniqueEnds H
  follows : ∀ t ∈ H, Follows σ H t

variable {A : Set (Set ℕ)} {σ : Scheme} {H : Set Tag} {D : Path} {i : SIndex}

theorem terminal_single (w : UniqueEnds H) {t : Tag} (h : t ∈ H)
    (e : t.stop = i) (l : Agree t.path D i) : Terminal H D i = t.carrier := by
  subst i
  refine Subset.antisymm ?_ fun _ r => ⟨t,h,rfl,l,r⟩
  rintro x ⟨u,m,d,q,z⟩
  have same := w t h u m d.symm (fun j a => (l j a).trans (q j a).symm)
  rwa [same]

theorem terminal_small (v : Sound σ A H) (D : Path) (i : SIndex) :
    InIdeal A (Terminal H D i) := by
  rcases (Terminal H D i).eq_empty_or_nonempty with e | ⟨x,t,h,w,l,_⟩
  · rw [e]; exact inIdeal_of_finite A finite_empty
  rw [terminal_single v.unique h w l]
  exact inIdeal_of_mem (v.mem t h)

private theorem miss_terminal (v : Sound σ A H) (D : Path) {t : Tag} (h : t ∈ H)
    {j} (l : j < t.stop) : (t.carrier ∩ Terminal H D j).Finite := by
  rcases (Terminal H D j).eq_empty_or_nonempty with e | ⟨x,u,m,w,q,_⟩
  · simp [e]
  rw [terminal_single v.unique m w q]
  exact v.ad.2 _ (v.mem t h) _ (v.mem u m) fun e =>
    l.ne (w.symm.trans (congrArg Tag.stop (v.inj m h e.symm)))

def Leaves (H : Set Tag) (D : Path) (i : SIndex) (a : Set ℕ) : Prop :=
  AlmostSubset a (exit H D i) ∧ ∀ j < i, (a ∩ exit H D j).Finite

theorem first_exit (v : Sound σ A H) (fresh : FreshAt H D i)
    (codes : ∀ j < i, D j = cut σ H D j ∨ D j = (cut σ H D j)ᶜ)
    {t : Tag} (h : t ∈ H) : ∃ j < i, Leaves H D j t.carrier := by
  let E := {j | j < i ∧ (t.stop = j ∨ t.path j ≠ D j)}
  have ne : E.Nonempty := by
    rcases lt_or_ge t.stop i with l | l
    · exact ⟨t.stop,l,Or.inl rfl⟩
    by_contra w
    exact fresh t h l fun j r => not_not.mp fun q => w ⟨j,r,Or.inr q⟩
  obtain ⟨j,hj,least⟩ := wellFounded_lt.has_min E ne
  have before : Agree t.path D j := fun k l => not_not.mp fun q =>
    least k ⟨l.trans hj.1,Or.inr q⟩ l
  have le : j ≤ t.stop := le_of_not_gt fun n =>
    least t.stop ⟨n.trans hj.1,Or.inl rfl⟩ n
  refine ⟨j,hj.1,?_,?_⟩
  · rcases le.eq_or_lt with e | l
    · exact almostSubset_of_subset fun _ r => Or.inr ⟨t,h,e.symm,before,r⟩
    have b := v.follows t h j l
    have eq := same_cut σ H before
    have neq : t.path j ≠ D j := hj.2.resolve_left l.ne'
    have r : t.path j = (D j)ᶜ := by
      have z := b.1
      rw [eq] at z
      rcases z with u | u <;> rcases codes _ hj.1 with w | w
      · exact (neq (u.trans w.symm)).elim
      · rw [u,w,compl_compl]
      · rw [u,w]
      · exact (neq (u.trans w.symm)).elim
    exact b.2.trans (almostSubset_of_subset (by rw [r]; exact subset_union_left))
  · intro k l
    have w := (v.follows t h k (l.trans_le le)).2
    rw [before k l] at w
    apply (w.union (miss_terminal v D h (l.trans_le le))).subset
    rintro _ ⟨a,q | q⟩
    · exact Or.inl ⟨a,q⟩
    · exact Or.inr ⟨a,q⟩

theorem exit_small (v : Sound σ A H) {X : Set ℕ} (hx : ¬ InIdeal A X)
    (l : i < stop σ H v.ad hx) : InIdeal A (X ∩ exit H (address σ H A X) i) := by
  apply ((early_small σ H v.ad hx l).union (terminal_small v (address σ H A X) i)).mono
  rintro _ ⟨a,b|b⟩
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr b

end InfinitaryCombinatorics.MADTheory.ShelahPlate

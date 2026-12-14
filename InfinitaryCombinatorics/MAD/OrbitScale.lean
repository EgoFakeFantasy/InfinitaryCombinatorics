import InfinitaryCombinatorics.MAD.OrbitFamily
import InfinitaryCombinatorics.Invariants.CategoryBounds

/-!
# Bounding and thinning for cofinitary orbits

We need one comparison, simultaneously for every old reduced path:
its endpoints are within finitely many iterates of a single increasing
bound, in both directions. A thin range intersects each such class in at
most one point at infinity. A fast map strictly increases the class.

This is a direct bounding argument for use in the construction in
Guzmán, *Katětov order on MAD families*, §5, Theorem 55.
-/

namespace InfinitaryCombinatorics.MADTheory.Orbit
open Set Cardinal Invariants Function Filter

noncomputable section

structure Scale where
  g : ℕ → ℕ
  mono : Monotone g
  grows : id ≤ g

variable {G : Scale} {S : Set Shift} {w : Word} {l : Letter}
  {f : Shift} {p q r : Point}

def Below (G : Scale) (p q : Point) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in cofinite, (rep p).1 n ≤ G.g^[k] ((rep q).1 n)

def Near (G : Scale) (p q : Point) : Prop := Below G p q ∧ Below G q p

def Rises (G : Scale) (p q : Point) : Prop := Below G p q ∧ ¬ Below G q p

theorem Below.refl (p : Point) : Below G p p :=
  ⟨0,Eventually.of_forall fun _ => le_rfl⟩

theorem Below.trans (h : Below G p q) (k : Below G q r) : Below G p r := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨i+j,(hi.and hj).mono fun n hn => ?_⟩
  rw [iterate_add_apply]
  exact hn.1.trans (G.mono.iterate i hn.2)

theorem Near.refl (p : Point) : Near G p p := ⟨Below.refl _,Below.refl _⟩
theorem Near.symm (h : Near G p q) : Near G q p := ⟨h.2,h.1⟩
theorem Near.trans (h : Near G p q) (k : Near G q r) : Near G p r :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

theorem Rises.trans (h : Rises G p q) (k : Rises G q r) : Rises G p r :=
  ⟨h.1.trans k.1,fun hh => h.2 (k.1.trans hh)⟩

theorem Rises.then_near (h : Rises G p q) (k : Near G q r) : Rises G p r :=
  ⟨h.1.trans k.1,fun hh => h.2 (k.1.trans hh)⟩

theorem Near.then_rises (h : Near G p q) (k : Rises G q r) : Rises G p r :=
  ⟨h.1.trans k.1,fun hh => k.2 (hh.trans h.1)⟩

def Bounds (G : Scale) (S : Set Shift) : Prop :=
  ∀ f ∈ S, ∀ p, Near G p (act f p)

theorem Bounds.edge (h : Bounds G S) (hl : l.1 ∈ S) (he : Edge l p q) :
    Near G p q := by
  unfold Edge at he
  split at he
  · rw [← he]
    exact h _ hl _
  · rw [← he]
    exact (h _ hl _).symm

theorem Bounds.path (h : Bounds G S) (hw : Over S w) (he : Path w p q) :
    Near G p q := by
  induction w generalizing q with
  | nil =>
    change p = q at he
    subst q
    exact Near.refl _
  | cons l w ih =>
    obtain ⟨r,hp,hr⟩ := he
    exact (ih (over_cons.mp hw).2 hp).trans (h.edge (over_cons.mp hw).1 hr)

theorem bounded (hs : #S < boundingNumber) : ∃ G, Bounds G S := by
  obtain ⟨g,hg⟩ := Cichon.bound_family hs
    (fun (f : S) n => max (f.1 n) (invFun f.1 n))
  let G : Scale := ⟨Cichon.hull g,fun _ _ h => max_le_max h
    (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))),
      fun _ => le_max_left _ _⟩
  refine ⟨G,fun f hf p => ?_⟩
  have k : ∀ᶠ n in cofinite, f n ≤ G.g n ∧ invFun f n ≤ G.g n := by
    rw [Nat.cofinite_eq_atTop,eventually_atTop]
    obtain ⟨N,hN⟩ := hg ⟨f,hf⟩
    exact ⟨N,fun n hn => max_le_iff.mp ((hN n hn).trans (Cichon.le_hull g le_rfl))⟩
  constructor
  · refine ⟨1,(((rep (act f p)).2.eventually k).and (rep_act f p)).mono fun n hn => ?_⟩
    have he := hn.2
    change (rep p).1 n ≤ G.g ((rep (act f p)).1 n)
    have hle := hn.1.2
    rw [he,comp_apply,leftInverse_invFun f.injective] at hle
    rw [he]
    exact hle
  · refine ⟨1,(((rep p).2.eventually k).and (rep_act f p)).mono fun n hn => ?_⟩
    rw [hn.2]
    exact hn.1.1

def Thin (G : Scale) (s : Set ℕ) : Prop :=
  ∀ ⦃p q : Point⦄, On p s → On q s → Near G p q → p = q

def Fast (G : Scale) (f : Shift) : Prop := ∀ p, Rises G p (act f p)

theorem rep_large (p : Point) (k : ℕ) : ∀ᶠ n in cofinite, k ≤ (rep p).1 n := by
  apply (rep p).2.eventually
  rw [Nat.cofinite_eq_atTop]
  exact eventually_ge_atTop k

theorem fast_of_jump (h : ∀ n, G.g^[n] n < f n) : Fast G f := by
  intro p
  constructor
  · refine ⟨0,(rep_act f p).mono fun n hn => ?_⟩
    rw [hn]
    exact le_trans (monotone_iterate_of_id_le G.grows (Nat.zero_le _) _) (h _).le
  · rintro ⟨k,hk⟩
    obtain ⟨n,hle,hn,he⟩ := (hk.and ((rep_large p k).and (rep_act f p))).exists
    rw [he] at hle
    exact (h _).not_ge (hle.trans (monotone_iterate_of_id_le G.grows hn _))

theorem thin_of_gap {s : Set ℕ}
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → G.g^[i] i < j) : Thin G s := by
  have one {x y : Point} (hx : On x s) (hy : On y s) (hxy : Below G x y) :
      ∀ᶠ n in cofinite, (rep x).1 n ≤ (rep y).1 n := by
    obtain ⟨k,hk⟩ := hxy
    refine ((Eventually.and hx hy).and (hk.and (rep_large y k))).mono fun n hn => ?_
    apply le_of_not_gt
    intro hlt
    exact (h _ hn.1.2 _ hn.1.1 hlt).not_ge
      (hn.2.1.trans (monotone_iterate_of_id_le G.grows hn.2.2 _))
  intro p q hp hq hn
  exact rep_eq.mpr (((one hp hq hn.1).and (one hq hp hn.2)).mono
    fun _ hh => le_antisymm hh.1 hh.2)

/-- Countably many prescribed infinite rows, with no disjointness
assumption. A single thin, fast range meets every row infinitely often. -/
theorem thin_rows (G : Scale) (Y : ℕ → Set ℕ) (hi : ∀ i, (Y i).Infinite) :
    ∃ h : Shift, Thin G (range h) ∧ Fast G h ∧ range h ⊆ ⋃ i, Y i ∧
      ∀ i, (Y i ∩ range h).Infinite := by
  let jump (n : ℕ) := G.g^[n] n
  have big (n : ℕ) : n ≤ jump n :=
    monotone_iterate_of_id_le G.grows (Nat.zero_le n) n
  have step (n t : ℕ) : ∃ k ∈ Y (Nat.unpair n).1, max (jump n) (jump t) < k := by
    obtain ⟨k,hk,hk'⟩ := (hi (Nat.unpair n).1).exists_notMem_finite
      (finite_le_nat (max (jump n) (jump t)))
    exact ⟨k,hk,lt_of_not_ge hk'⟩
  choose pick hn hlt using step
  let x : ℕ → ℕ := Nat.rec (pick 0 0) (fun n t => pick (n+1) t)
  have hx (n : ℕ) : x n ∈ Y (Nat.unpair n).1 ∧ jump n < x n := by
    cases n with
    | zero => exact ⟨hn 0 0,(le_max_left _ _).trans_lt (hlt 0 0)⟩
    | succ i => exact ⟨hn (i+1) (x i),(le_max_left _ _).trans_lt (hlt (i+1) (x i))⟩
  have hgap (n : ℕ) : jump (x n) < x (n+1) :=
    (le_max_right _ _).trans_lt (hlt (n+1) (x n))
  have hm : StrictMono x :=
    strictMono_nat_of_lt_succ (fun n => (big _).trans_lt (hgap n))
  let h : Shift := ⟨x,hm.injective⟩
  refine ⟨h,thin_of_gap ?_,fast_of_jump (fun n => (hx n).2),?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    exact (hgap i).trans_le (hm.monotone (Nat.succ_le_of_lt (hm.lt_iff_lt.mp hij)))
  · rintro _ ⟨i,rfl⟩
    exact mem_iUnion.mpr ⟨_,(hx i).1⟩
  · intro i
    apply infinite_of_forall_exists_gt
    intro j
    refine ⟨h (Nat.pair i j),⟨?_,mem_range_self _⟩,
      ((Nat.right_le_pair _ _).trans (big _)).trans_lt (hx _).2⟩
    simpa [h] using (hx (Nat.pair i j)).1

end
end InfinitaryCombinatorics.MADTheory.Orbit

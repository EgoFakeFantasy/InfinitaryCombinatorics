import Formalizations.CHBracket.Transfinite

/-!
# Countable decisions with an explicit bound on the size of each front

At stage n include the first n+1 terms from each of the first n+1
support enumerations. No enumeration is required to be canonical
under refinement.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

theorem listing_size (q : Full D) (m : ℕ) : (q.listing m).card ≤ m+1 := by
  refine Finset.card_image_le.trans ?_
  rw [← Nat.card_Iic m]
  refine Finset.card_le_card_of_injOn q.number (fun x hx => ?_) q.number_inj.injOn
  exact Finset.mem_Iic.mpr ((q.finite_list m).mem_toFinset.mp hx)

theorem Pure.of_sub {g j : Guard Λ} {p q : Full D} (u : Pure g p q) (le : j ≤ g) :
    Pure j p q := u.reduce le.1 le.2

theorem runs (p : Full D) (U : Finset Λ) (step : Guard Λ → Full D → Full D) :
    ∃ (a : ℕ → Full D) (B : ℕ → ℕ → Finset Λ), a 0 = p ∧ B 0 = (fun _ => U) ∧
      (∀ i n, B (i+1) n = B i n ∪ (a i).listing n) ∧ ∀ i, a (i+1) = step (B (i+1) i,i) (a i) := by
  let M := Full D × (ℕ → Finset Λ)
  let collect (x : M) (i : ℕ) := x.2 i ∪ x.1.listing i
  let run : ℕ → M := Nat.rec (motive := fun _ => M) (p,fun _ => U)
    (fun n x => (step (collect x n,n) x.1,collect x))
  exact ⟨fun n => (run n).1,fun n => (run n).2,rfl,rfl,fun _ _ => rfl,fun _ => rfl⟩

variable [WellFoundedLT Λ]

/-- A fixed finite seed can be included at every step, for instance
to separate product arguments on the first real. -/
theorem omega_fusion (p : Full D) (U : Finset Λ) (R : Guard Λ → Full D → Prop)
    (down : ∀ g q r, Pure g q r → R g q → R g r)
    (dense : ∀ g q, ∃ r, Pure g q r ∧ R g r) :
    ∃ r ≤ p, ∃ S : ℕ → Finset Λ, Monotone S ∧
      ∀ n, U ⊆ S n ∧ (S n).card ≤ U.card + (n+1)*(n+1) ∧ R (S n,n) r := by
  choose step ps good using dense
  obtain ⟨a,B,a0,B0,acc,advance⟩ := runs p U step
  let S (n : ℕ) := B (n+1) n
  let g (n : ℕ) : Guard Λ := (S n,n)
  have inc (n) : Monotone (B n) := by
    induction n with
    | zero => rw [B0]; exact monotone_const
    | succ n ih =>
      intro i j l
      rw [acc,acc]
      exact Finset.union_subset_union (ih l) ((a n).lists l)
  have more (n) : S n ⊆ S (n+1) := by
    have l : S n ⊆ B (n+1) (n+1) := inc (n+1) (Nat.le_succ n)
    unfold S at *
    rw [acc (n+1)]
    exact l.trans Finset.subset_union_left
  have mono : Monotone S := monotone_nat_of_le_succ more
  have seed (n) : U ⊆ S n := by
    have z : U ⊆ S 0 := by simp [S,acc,B0]
    exact z.trans (mono (Nat.zero_le n))
  have bound (n i : ℕ) : (B n i).card ≤ U.card + n*(i+1) := by
    induction n with
    | zero => simp [B0]
    | succ n ih =>
      rw [acc,Nat.succ_mul,← Nat.add_assoc]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih (listing_size _ _))
  have keep (n) : Pure (g n) (a n) (a (n+1)) := by rw [advance]; exact ps _ _
  have desc : Antitone a := antitone_nat_of_succ_le fun n => (keep n).sub
  have later (i j) (l : i ≤ j) : Pure (g i) (a i) (a j) := by
    induction j, l using Nat.le_induction with
    | base => exact .refl _ _
    | succ j le ih => exact ih.trans ((keep j).of_sub ⟨mono le,le⟩)
  have protect (v : Λ) (m : ℕ) :
      ∃ q, ∀ᶠ i in atTop, Pure ({v},m) q (a i) := by
    by_cases ex : ∃ i, v ∈ (a i).supp
    · obtain ⟨i,hi⟩ := ex
      obtain ⟨k,hk⟩ := (a i).listed hi
      let j := max (max i k) m
      have ij : i ≤ j := (le_max_left _ _).trans (le_max_left _ _)
      have kj : k ≤ j := (le_max_right _ _).trans (le_max_left _ _)
      have mem : v ∈ B (i+1) j := by
        rw [acc]
        exact Finset.mem_union_right _ ((a i).lists kj hk)
      have grow (l : ℕ) : B l j ⊆ B (l+1) j := by
        rw [acc]
        exact Finset.subset_union_left
      have vj : v ∈ S j := (monotone_nat_of_le_succ grow (Nat.succ_le_succ ij)) mem
      exact ⟨a j,(eventually_ge_atTop j).mono fun l hl =>
        (later _ _ hl).reduce (Finset.singleton_subset_iff.mpr vj) (le_max_right _ _)⟩
    push Not at ex
    refine ⟨⊤,Eventually.of_forall fun i => ⟨le_top,fun x l hl => ?_⟩⟩
    have e : l = v := Finset.mem_singleton.mp hl
    subst l
    rw [pull_fixed _ (ex i)]
  let E : Sequence ℕ D := ⟨a,desc,protect⟩
  refine ⟨E.fusion,(E.fusion_le 0).trans_eq a0,S,mono,fun n => ⟨seed n,bound (n+1) n,?_⟩⟩
  have u : Pure (g n) (a (n+1)) E.fusion :=
    E.retain ((eventually_ge_atTop (n+1)).mono fun j h =>
      (later (n+1) j h).of_sub ⟨more n,Nat.le_succ _⟩)
  apply down _ _ _ u
  rw [advance]
  exact good (g n) (a n)

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

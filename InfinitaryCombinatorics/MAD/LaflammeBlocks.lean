import InfinitaryCombinatorics.MAD.LaflammeAD

/-!
# Countable demands on finite blocks

Specialized bookkeeping for Miller's filter Hechler/Laver dichotomy
(arXiv:1204.5198, Lemmas 5–6 and Theorem 8). A demand on a prospective
small set can be certified by countably many positive rows of nonempty
finite blocks. The carrier consists of the actual subsets of ℕ.
-/

namespace InfinitaryCombinatorics.SetIdeal.Laflamme
open Set
variable {J : SetIdeal ℕ} {P Q : Set ℕ → Prop}

/-- A countable family of dual-universal rows suffices for P. -/
def Demand (J : SetIdeal ℕ) (P : Set ℕ → Prop) : Prop :=
  ∃ F : ℕ → Set (Set ℕ), (∀ n, J.FinPositive (F n)) ∧
    ∀ b, (∀ n, ∃ s ∈ F n, s ⊆ b) → P b

theorem Demand.realize (h : Demand J P) (hs : ShelahSteprans J) :
    ∃ b, J.Small (· ∈ b) ∧ P b := by
  obtain ⟨F,hF,h⟩ := h
  obtain ⟨b,hb,h'⟩ := hs.select_nat F hF
  exact ⟨b,hb,h _ h'⟩

theorem Demand.mono (h : Demand J P) (hp : ∀ b, P b → Q b) : Demand J Q := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F,hF,fun b hb => hp b (h b hb)⟩

theorem demand_true (hj : J.IsProper) (h : ∀ b, P b) : Demand J P := by
  let R := {s : Set ℕ | s.Finite ∧ s.Nonempty}
  have hr : FinPositive J R := by
    refine ⟨fun _ hs => hs,fun b hb => ?_⟩
    obtain ⟨x,_,hx⟩ := not_subset.mp
      (show ¬ (univ : Set ℕ) ⊆ b from fun he => hj (J.subset_small hb he))
    exact ⟨{x},⟨finite_singleton x,singleton_nonempty x⟩,
      disjoint_singleton_left.mpr hx⟩
  exact ⟨fun _ => R,fun _ => hr,fun b _ => h b⟩

theorem demand_all {ι : Type} [Countable ι] [Nonempty ι] {R : ι → Set ℕ → Prop}
    (h : ∀ i, Demand J (R i)) : Demand J (fun b => ∀ i, R i b) := by
  unfold Demand at h
  choose F hF h using h
  obtain ⟨e,he⟩ := exists_surjective_nat (ι × ℕ)
  refine ⟨fun n => F (e n).1 (e n).2,fun _ => hF _ _,fun b hb i => h i b (fun j => ?_)⟩
  obtain ⟨n,hn⟩ := he (i,j)
  simpa only [hn] using hb n

theorem Demand.and (hp : Demand J P) (hq : Demand J Q) :
    Demand J (fun b => P b ∧ Q b) := by
  let D (x : Bool) := if x then P else Q
  have h : ∀ x, Demand J (D x) := by
    rintro (_|_)
    · exact hq
    · exact hp
  exact (demand_all h).mono fun _ h' => ⟨h' true,h' false⟩

/-- The successor rule. Once a required block is selected we may
continue with its own demands. There are only countably many distinct
blocks, even when a block was chosen in response to an arbitrary small set. -/
theorem demand_step (hj : J.IsProper) (p : Finset ℕ → Set ℕ → Prop)
    (h : ∀ a : Move J, ∃ s : Finset ℕ, s.Nonempty ∧
      Disjoint (s : Set ℕ) a.val ∧ Demand J (p s)) :
    Demand J (fun b => ∃ s : Finset ℕ, ↑s ⊆ b ∧ p s b) := by
  classical
  let F := {u : Set ℕ | ∃ s : Finset ℕ, (s : Set ℕ) = u ∧ s.Nonempty ∧ Demand J (p s)}
  have hf : FinPositive J F := by
    constructor
    · rintro _ ⟨s,rfl,hs,_⟩
      exact ⟨s.finite_toSet,hs⟩
    · intro a ha
      obtain ⟨s,hs,hd,he⟩ := h ⟨a,ha⟩
      exact ⟨_,⟨s,rfl,hs,he⟩,hd⟩
  have head : Demand J (fun b => ∃ u ∈ F, u ⊆ b) :=
    ⟨fun _ => F,fun _ => hf,fun _ ht => ht 0⟩
  have tail (s : Finset ℕ) : Demand J (fun b => Demand J (p s) → p s b) := by
    by_cases hp : Demand J (p s)
    · exact hp.mono fun _ h' _ => h'
    · exact demand_true hj fun _ h' => False.elim (hp h')
  refine (head.and (demand_all tail)).mono ?_
  rintro b ⟨⟨_,⟨s,rfl,_,hp⟩,hsub⟩,hh⟩
  exact ⟨s,hsub,hh s hp⟩

end InfinitaryCombinatorics.SetIdeal.Laflamme

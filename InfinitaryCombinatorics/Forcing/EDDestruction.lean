import InfinitaryCombinatorics.Forcing.Hechler
import InfinitaryCombinatorics.Forcing.MathiasReal
import InfinitaryCombinatorics.Forcing.RandomSlalom
import InfinitaryCombinatorics.Invariants.Slaloms

/-!
# A uniform obstruction to preserving old maximal ED families

Raghavan, *Maximal almost disjoint families of functions*, Definition
26 and the observation at the beginning of page 14. A single name
eventually different from all old reals witnesses the destruction of
all old maximal ED families, even if tested only against families of
one particular realized size. The order of these quantifiers matters.
We use the ordinary Mathias order, not Mathias over a fixed filter.
-/

namespace InfinitaryCombinatorics.Forcing.EDDestruction

open MADTheory Invariants Set Cardinal

/-- The orbit of any realized size of maximal ED families covers every
ground function. Transpose the values of one member and the target at
each coordinate, applying the same transpositions to the whole family. -/
theorem cover {A : Set (ℕ → ℕ)} (hA : MaximalED A) (f : ℕ → ℕ) :
    ∃ F, MaximalED F ∧ #F = #A ∧ f ∈ F := by
  classical
  obtain ⟨g,hg,_⟩ := hA.2 f
  let T (x : ℕ → ℕ) (n : ℕ) := Equiv.swap (g n) (f n) (x n)
  have inv (x) : T (T x) = x := by funext n; simp [T]
  have inj : Function.Injective T := Function.LeftInverse.injective inv
  have keep (x y) : ED (T x) (T y) ↔ ED x y := by
    unfold ED
    simp only [T,Equiv.apply_eq_iff_eq]
  refine ⟨T '' A,⟨?_,?_⟩,mk_image_eq inj,⟨g,hg,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    exact (keep _ _).mpr (hA.1 hx hy (fun he => ne (congrArg T he)))
  · intro x
    obtain ⟨y,hy,hit⟩ := hA.2 (T x)
    exact ⟨T y,mem_image_of_mem T hy,fun e => hit (by rw [← keep,inv]; exact e)⟩
  funext n
  simp [T]

variable {B : Type} [CompleteBooleanAlgebra B]

/-- Boolean value that this name is ED from every old member. -/
noncomputable def misses (v : ℕ → ℕ → B) (A : Set (ℕ → ℕ)) : B :=
  ⨅ f : A, tailValue different (checkName B f.val) v

noncomputable def allOld (v : ℕ → ℕ → B) : B :=
  ⨅ f : ℕ → ℕ, tailValue different (checkName B f) v

theorem allOld_le (v : ℕ → ℕ → B) (A) : allOld v ≤ misses v A :=
  le_iInf fun f => iInf_le _ f.val

/-- The same witness in all the meets, not a different name for each
old family, nor just pointwise permission to choose one. -/
theorem allOld_eq {A : Set (ℕ → ℕ)} (hA : MaximalED A) (v : ℕ → ℕ → B) :
    allOld v = ⨅ F : Set (ℕ → ℕ), ⨅ _ : MaximalED F, ⨅ _ : #F = #A, misses v F := by
  refine le_antisymm (le_iInf fun F => le_iInf fun _ => le_iInf fun _ => allOld_le v F)
    (le_iInf fun f => ?_)
  obtain ⟨F,hF,e,hf⟩ := cover hA f
  exact iInf_le_of_le F (iInf_le_of_le hF (iInf_le_of_le e (iInf_le _ (⟨f,hf⟩ : F))))

theorem allOld_minimum (v : ℕ → ℕ → B) :
    allOld v = ⨅ F : Set (ℕ → ℕ), ⨅ _ : MaximalED F, ⨅ _ : #F = edNumber, misses v F := by
  obtain ⟨D,hD,_⟩ := exists_vanDouwen
  obtain ⟨A,hA,e⟩ := minimumSize_attained ⟨_,maximalED_of_vanDouwen hD⟩
  simpa only [e,edNumber] using allOld_eq hA v

theorem dominating_le (v : ℕ → ℕ → B) :
    (⨅ f : ℕ → ℕ, leStar (checkName B f) v) ≤ allOld v := by
  refine le_iInf fun f => iInf_le_of_le (fun n => f n + 1) ?_
  refine iSup_le fun k => le_iSup_of_le k ?_
  refine le_iInf fun n => le_iInf fun kn => le_iInf fun a =>
    le_iInf fun b => le_iInf fun bad => ?_
  have e : a = b := not_not.mp bad
  subst b
  by_cases eq : f n = a
  · subst a
    refine iInf_le_of_le n (iInf_le_of_le kn (iInf_le_of_le (f n+1)
      (iInf_le_of_le (f n) (iInf_le_of_le (Nat.not_succ_le_self _) ?_))))
    simp [checkName]
  simp [checkName,eq]

/-- Strong negative conclusion: a single name works on the top condition. -/
def Uniform (B : Type) [CompleteBooleanAlgebra B] : Prop :=
  ∃ v : ℕ → ℕ → B, PartitionName v ∧ allOld v = ⊤

theorem Uniform.simultaneous (h : Uniform B) :
    ∃ v : ℕ → ℕ → B, PartitionName v ∧ ∀ F, MaximalED F → misses v F = ⊤ := by
  obtain ⟨v,hv,top⟩ := h
  exact ⟨v,hv,fun F _ => top_unique (top.ge.trans (allOld_le v F))⟩

theorem Uniform.of_dominating {v : ℕ → ℕ → B} (hv : PartitionName v)
    (h : ∀ f, leStar (checkName B f) v = ⊤) : Uniform B :=
  ⟨v,hv,top_unique ((le_iInf fun f => (h f).ge).trans (dominating_le v))⟩

theorem mathias : Uniform Mathias.Algebra := by
  obtain ⟨v,hv,hit⟩ := Mathias.dominates
  exact Uniform.of_dominating hv hit

theorem hechler : Uniform (Completion Hechler.Poset) :=
  Uniform.of_dominating Hechler.large.free.partition (fun f => (Hechler.dominates f).2)

theorem eventuallyDifferent : Uniform (Completion EventuallyDifferent.Poset) :=
  ⟨_,EventuallyDifferent.large.free.partition,
    top_unique (le_iInf fun f => (EventuallyDifferent.avoids f).2.ge)⟩

theorem random {I : Type} [Nonempty I] : Uniform (Random.Product.Algebra I) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨w,hw,miss⟩ := Random.Product.escapes_ground i (fun _ => 1)
  refine ⟨w,hw,top_unique (le_iInf fun f => ?_)⟩
  let s : Localization.NatSlalom (fun _ => 1) := ⟨fun n => {f n},fun n => by simp⟩
  refine (miss s).ge.trans (iSup_le fun k => le_iSup_of_le k ?_)
  refine le_iInf fun n => le_iInf fun kn => le_iInf fun a =>
    le_iInf fun b => le_iInf fun bad => ?_
  have e : a = b := not_not.mp bad
  subst b
  by_cases eq : f n = a
  · subst a
    refine iInf_le_of_le n (iInf_le_of_le kn (iInf_le_of_le (f n)
      (iInf_le_of_le (show f n ∈ s.val n from Finset.mem_singleton_self _) ?_)))
    simp [checkName]
  simp [checkName,eq]

end InfinitaryCombinatorics.Forcing.EDDestruction

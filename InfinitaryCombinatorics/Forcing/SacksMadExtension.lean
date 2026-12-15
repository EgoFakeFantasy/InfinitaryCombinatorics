import InfinitaryCombinatorics.Forcing.SacksTraceEscape

/-!
# MADs preserved by Sacks forcing at cov(𝓜) = 𝔠

Brendle–Yatabe, Theorem 3.4.1, in extension form. Bookkeep all
injective labels on the binary tree. A positive pullback for a single
old member suffices, and this obligation persists under every
subsequent extension. The conclusion concerns one Sacks forcing.
-/

namespace InfinitaryCombinatorics.Forcing.Sacks

open Set SetIdeal Cardinal Invariants Invariants.Cichon MADTheory

variable {A : Set (Set ℕ)}

def LabelHit (A : Set (Set ℕ)) : Prop :=
  ∀ f : List Bool → ℕ, Function.Injective f → ∃ a ∈ A, Positive trace (f ⁻¹' a)

theorem labelHit_mad (ha : R0.AlmostDisjoint A) (hit : LabelHit A) : MAD A := by
  refine ⟨ha,fun Y hy => ?_⟩
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (List Bool)
  let g (t : List Bool) := (hy.natEmbedding Y (e t)).val
  have inj : Function.Injective g :=
    Subtype.val_injective.comp ((hy.natEmbedding Y).injective.comp he)
  obtain ⟨a,ha',h⟩ := hit g inj
  refine ⟨a,ha',fun fin => h (trace_of_finite ((fin.preimage inj.injOn).subset ?_))⟩
  exact fun t ht => ⟨(hy.natEmbedding Y (e t)).property,ht⟩

theorem labelHit_preserves (ha : R0.AlmostDisjoint A) (hit : LabelHit A)
    {v : ℕ → Algebra} {p : Algebra} (inf : p ≤ infiniteValue v)
    (miss : ∀ a ∈ A, p ≤ finiteOn v a) : p = ⊥ := by
  by_contra pos
  have red := trace_reduction (J := generatedIdeal A) pos inf
    (fun _ hs => finiteOn_ideal hs miss)
  obtain ⟨f,inj,hf⟩ := (trace_iff_injective (generated_admissible ha)).mp red
  obtain ⟨a,m,h⟩ := hit f inj
  exact h (hf a (inIdeal_of_mem m))

theorem extension_of_cov_category (cov : covering category = 𝔠)
    (ha : R0.AlmostDisjoint A) (size : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ LabelHit D ∧
      ∀ (v : ℕ → Algebra) (p : Algebra), p ≤ infiniteValue v →
        (∀ a ∈ D, p ≤ finiteOn v a) → p = ⊥ := by
  let P (f : List Bool → ℕ) (D : Set (Set ℕ)) :=
    Function.Injective f → ∃ a ∈ D, Positive trace (f ⁻¹' a)
  have step (f : List Bool → ℕ) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B)
      (hs : #B < 𝔠) : ∃ b, ADFamily (insert b B) ∧ ∀ D, insert b B ⊆ D → P f D := by
    by_cases ok : P f B
    · obtain ⟨b,m⟩ := hb.1.nonempty
      refine ⟨b,by rw [insert_eq_of_mem m]; exact hb.2,fun D h inj => ?_⟩
      obtain ⟨a,k,l⟩ := ok inj
      exact ⟨a,h (mem_insert_of_mem _ k),l⟩
    have inj : Function.Injective f := by
      by_contra h
      exact ok (fun i => (h i).elim)
    have old : ∀ a ∈ B, trace.Small (· ∈ f ⁻¹' a) :=
      fun a m => of_not_not fun bad => ok (fun _ => ⟨a,m,bad⟩)
    obtain ⟨b,hi,ho,pos⟩ := trace_escape hb.1.nonempty (hs.trans_eq cov.symm) inj old
    exact ⟨b,ad_insert_orthogonal hb.2 hi ho,fun _ h _ => ⟨b,h (mem_insert _ _),pos⟩⟩
  have ht : #(List Bool → ℕ) ≤ 𝔠 := by
    simp only [mk_arrow,lift_id,mk_nat]
    exact (power_le_power_left aleph0_ne_zero
      (mk_le_aleph0_iff.mpr (inferInstance : Countable (List Bool)))).trans_eq aleph0_power_aleph0
  obtain ⟨D,sub,ad,hit⟩ := run_ad ht P ha size step
  exact ⟨D,sub,labelHit_mad ad hit,hit,fun _ _ => labelHit_preserves ad hit⟩

theorem mad_of_cov_category (cov : covering category = 𝔠) :
    ∃ D, MAD D ∧ ∀ (v : ℕ → Algebra) (p : Algebra), p ≤ infiniteValue v →
      (∀ a ∈ D, p ≤ finiteOn v a) → p = ⊥ := by
  obtain ⟨A,hA,hc⟩ := countable_seed
  obtain ⟨D,_,hd,_,h⟩ := extension_of_cov_category cov hA
    ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum)
  exact ⟨D,hd,h⟩

end InfinitaryCombinatorics.Forcing.Sacks

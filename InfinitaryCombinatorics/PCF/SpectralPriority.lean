import InfinitaryCombinatorics.PCF.SpectralCreditDemand

/-!
# Reserving the first requests

Any natural number of earlier requests may be reserved, independently
for each label. The set of all requests need not itself be small.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- Only finitely many requests have fewer than n predecessors. -/
theorem finite_spectral_priority (S : Set Cardinal.{u}) (n : ℕ) :
    {ν | ν ∈ S ∧ ¬∃ F : Finset Cardinal.{u}, n ≤ F.card ∧
      ∀ ρ ∈ F, ρ ∈ S ∧ ρ < ν}.Finite := by
  classical
  induction n generalizing S with
  | zero =>
    exact (finite_empty.subset fun _ h => (h.2 ⟨∅,le_rfl,by simp⟩).elim)
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨α,hα,first⟩ := Cardinal.lt_wf.has_min S ne
    apply ((ih (S \ {α})).insert α).subset
    intro ν h
    by_cases e : ν = α
    · exact mem_insert_iff.mpr (Or.inl e)
    refine mem_insert_of_mem α ⟨⟨h.1,e⟩,?_⟩
    rintro ⟨F,hF,q⟩
    have hf : α ∉ F := fun f => (q α f).1.2 rfl
    apply h.2
    refine ⟨insert α F, by rw [Finset.card_insert_of_notMem hf]; exact Nat.succ_le_succ hF,?_⟩
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl|t
    · exact ⟨hα,lt_of_le_of_ne (not_lt.mp (first ν h.1)) (Ne.symm e)⟩
    exact ⟨(q _ t).1.1,(q _ t).2⟩

/-- Credit each label to itself and to its first n genuine requests,
where the assignment n can depend on the label. -/
theorem finite_early_credits (S : Cardinal.{u} → Set Cardinal.{u})
    (n : Cardinal.{u} → ℕ) :
    FiniteCredits (fun ν => {x | x = ν ∨ (ν ∈ S x ∧
      ¬∃ F : Finset Cardinal.{u}, n x ≤ F.card ∧ ∀ ρ ∈ F, ρ ∈ S x ∧ ρ < ν)}) := by
  intro x
  exact ((finite_spectral_priority (S x) (n x)).insert x).subset
    fun _ h => mem_insert_iff.mpr (Or.imp_left Eq.symm h)

end InfinitaryCombinatorics.PCF

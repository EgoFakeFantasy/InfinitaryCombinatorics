import InfinitaryCombinatorics.PCF.SpectralPriority

/-!
# Recurrent labels below a single demand

Apply the credits to earlier ranks whose chosen generators actually
support the label. Recurrence is forced on every generator at the
witness rank, even though the earlier choices are completely arbitrary.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- Labels occurring on the selected test and on the prescribed number
of strictly earlier tests. All earlier tests also carry a large demand. -/
def spectralRecurrent (a : I → Cardinal.{u}) (μ : Cardinal.{u})
    (P : Set Cardinal.{u}) (W : Cardinal.{u} → Set I)
    (n : Cardinal.{u} → ℕ) (ν : Cardinal.{u}) : Set Cardinal.{u} :=
  {x | μ < x ∧ x < ν ∧ x ∉ P ∧ OnSupport a (W ν) x ∧
    ∃ F : Finset Cardinal.{u}, n x ≤ F.card ∧ ∀ ρ ∈ F,
      ρ ∈ spectralDebts a μ P ∧ x < ρ ∧ ρ < ν ∧ OnSupport a (W ρ) x}

/-- Failure forces large recurrent traces on every representative of
one true rank. The multiplicities are prescribed before finding it. -/
theorem spectral_recurrence
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (hpre : ∀ χ < μ, (belowIdeal a μ).Small (· ∈ {i | a i ≤ χ}))
    (old : LightBook a {ν | Possible a ν ∧ ν ≤ μ})
    (bad : ¬ HasSpectralSystem a) (P : Set Cardinal.{u}) (pay : #P ≤ lift.{u+1} μ)
    (W : Cardinal.{u} → Set I) (hW : ∀ ν ∈ spectralDebts a μ P, Generates a ν (W ν))
    (n : Cardinal.{u} → ℕ) :
    ∃ ν ∈ spectralDebts a μ P, ∀ T, Generates a ν T →
      lift.{u+1} μ ≤ #↥(spectralRecurrent a μ P W n ν ∩ {x | OnSupport a T x} : Set _) := by
  classical
  let S (x : Cardinal.{u}) :=
    {ρ | ρ ∈ spectralDebts a μ P ∧ x < ρ ∧ OnSupport a (W ρ) x}
  obtain ⟨ν,hn,many⟩ :=
    spectral_credit_demand hr hp sep hpre old bad P pay _ (finite_early_credits S n)
  refine ⟨ν,hn,fun T ht => ?_⟩
  have meet : Generates a ν (T ∩ W ν) := ht.replace
    ((belowIdeal a _).subset_small (ht.unique_mod (hW _ hn)).1
      (fun _ h => ⟨h.1,fun p => h.2 ⟨h.1,p⟩⟩))
    ((belowIdeal a _).subset_small ht.small inter_subset_left)
  apply (many _ meet).trans
  apply mk_le_mk_of_subset
  intro x hx
  have pt : OnSupport a T x := hx.1.2.mono inter_subset_left
  have pw : OnSupport a (W ν) x := hx.1.2.mono inter_subset_right
  have low : x < ν := lt_of_le_of_ne
    (Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp ht.small _ pt))
    (fun he => hx.2 (Or.inr (Or.inl he)))
  refine ⟨⟨hx.1.1,low,fun h => hx.2 (Or.inl h),pw,?_⟩,pt⟩
  have req : ν ∈ S x := ⟨hn,low,pw⟩
  by_contra h
  apply hx.2
  refine Or.inr (Or.inr ⟨req,?_⟩)
  rintro ⟨F,card,prev⟩
  exact h ⟨F,card,fun ρ p => ⟨(prev ρ p).1.1,(prev ρ p).1.2.1,
    (prev ρ p).2,(prev ρ p).1.2.2⟩⟩

end InfinitaryCombinatorics.PCF

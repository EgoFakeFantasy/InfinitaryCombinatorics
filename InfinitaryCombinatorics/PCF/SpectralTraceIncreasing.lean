import InfinitaryCombinatorics.PCF.SpectralTraceObstruction

/-!
# A strictly increasing cofinal axis

The axis is chosen inside the original failed range; even the new
Fréchet ideal has the same true value.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- We do not replace the family by arbitrary regular factors.
Both the ordinal of the limit and the value of the scale are retained. -/
theorem DemandLevel.increasing_axis (h : DemandLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) :
    ∃ f : ℕ → I, StrictMono (a ∘ f) ∧ (∀ n, a (f n) < μ) ∧
      (∀ θ < μ, ∃ n, θ < a (f n)) ∧
      HasTrueCofinality (frame a ((Ideal.finiteSet ℕ).pushforward f)) (length ν) := by
  classical
  obtain ⟨e,t,_,raw,_,w⟩ := h.pure_axis hr hp sep
  have low (n) : a (e n) < μ := t.2.2.2.2.1 _
    (subset_pcfClosure hr (range e) (mem_range_self n)) (t.2.2.2.1 _ (mem_range_self n))
  have unb (θ) (l : θ < μ) : ∃ n, θ < a (e n) := by
    obtain ⟨ρ,lt,up,p⟩ := t.2.2.2.2.2 θ l
    obtain ⟨_,⟨n,rfl⟩,rfl⟩ := raw ρ p (up.trans t.2.1).ne
    exact ⟨n,lt⟩
  choose next above using fun n k => unb _ (max_lt (low n) (low k))
  let d : ℕ → ℕ := Nat.rec 0 (fun n k => next n k)
  let f (n) := e (d n)
  have inc : StrictMono (a ∘ f) := strictMono_nat_of_lt_succ fun n =>
    (le_max_right _ _).trans_lt (above n (d n))
  refine ⟨f,inc,fun n => low _,?_,?_⟩
  · intro θ lt
    obtain ⟨n,l⟩ := unb θ lt
    exact ⟨n+1,l.trans ((le_max_left _ _).trans_lt (above n (d n)))⟩
  apply spectral_trace_tcf hr hp
  intro U hu le
  apply w U hu
  · intro i eq
    subst U
    have sm : (Ideal.finiteSet ℕ).Small (fun n => f n = i) :=
      (finite_singleton i).preimage (Function.Injective.injOn (inc.injective.of_comp))
    exact le (fun j => j = i) sm rfl
  intro sm
  exact hu.not_small_and_compl_small _ ⟨sm,le _ ((Ideal.finiteSet ℕ).eventually_of_forall
    (P := fun n => f n ∈ range e) fun n => mem_range_self (d n))⟩

end InfinitaryCombinatorics.PCF

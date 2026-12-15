import InfinitaryCombinatorics.PCF.SlabPseudopower

/-!
# The whole-slab alternative on a synchronized terminal ladder

All rows here are genuine finite successors, not just formal
coordinates of a progressive array. Every dominating family
of cutoffs detects singulars with the actual terminal value in
their countable representation spectrum.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {e : ℕ → I} {B : Cardinal.{u} → Set (I × ℕ)}

/-- Either the whole slab has a τ-scale modulo finite sites, or
there is a cofinal family of genuine lower values, of cofinality
in [𝔟,𝔡], with large ordinary pp arbitrarily high below their supremum. -/
def RawSlabAlternative (k : I → Cardinal.{u}) (e : ℕ → I)
    (B : Cardinal.{u} → Set (I × ℕ)) (τ : Cardinal.{u}) : Prop :=
  let K := (Ideal.finiteSet ℕ).pushforward e
  let r := fun i : I => fun n : ℕ => (i,n+1)
  (∃ d, HasTrueCofinality (frame (rowArray k) (heightSlab K r d)) (length τ)) ∨
  ∃ b V f, SlabAscent (rowArray k) r K B τ b V f ∧
    (∀ d, HasTrueCofinality (frame (pairedRow k (f d)) (V d)) (length (b d))) ∧
    ∃ (θ χ : Cardinal.{u}) (_ : θ.IsRegular) (v : Point θ → I → ℕ),
      lift.{u} Invariants.boundingNumber ≤ θ ∧ θ ≤ lift.{u} Invariants.dominatingNumber ∧
      χ.ord.cof = θ ∧ χ ≤ τ ∧ StrictMono (b ∘ v) ∧ Factors (b ∘ v) χ ∧
      (∀ d, ∃ x, b d < b (v x)) ∧
      ∀ S : Set (I → ℕ), (∀ d : I → ℕ, ∃ g ∈ S, K.Eventually fun i => d i ≤ g i) →
        SmallOn b ℵ₀ S τ ∧ ∀ ξ < χ, ∃ ν, ξ < ν ∧ ν < χ ∧ ν.IsSingular ∧ ν.ord.cof = ℵ₀ ∧
          FactorLimit (fun y : S => b y.val) ν ∧ Represented ν ℵ₀ τ ∧ τ ≤ pseudopower ν

theorem rawSlab_of_trace (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (he : Function.Injective e)
    (hs : SpectralTrace (fun i => Order.succ (omegaStep (k i))) ((Ideal.finiteSet ℕ).pushforward e) τ τ) :
    RawSlabAlternative k e B τ := by
  let K := (Ideal.finiteSet ℕ).pushforward e
  let r := fun i : I => fun n : ℕ => (i,n+1)
  have hb : SlabBasis (rowArray k) r K B τ := by
    refine ⟨Ideal.finiteSet_isProper.pushforward _,rowArray_regular hk,
      rowArray_progressive hk hp,hB,?_⟩
    intro V hv hl
    obtain ⟨ρ,_,ht⟩ := ultra_tcf_indexed (a := fun i => Order.succ (omegaStep (k i)))
      (fun i => rowArray_regular hk (i,0)) hv
    obtain ⟨h1,h2⟩ := hs.1 _ hv hl ρ ht
    rw [le_antisymm h2 h1] at ht
    exact raw_height_trap hk hp hw hB hv ht
  rcases hb.alternatives with h|⟨b,V,f,h⟩
  · exact Or.inl h
  obtain ⟨θ,χ,hθ,v,hlo,hhi,hc,hχ,hm,hf,hco⟩ := h.cut he
  have hc' : ℵ₀ < χ.ord.cof := by
    rw [hc]
    exact lt_of_lt_of_le (by simpa using
      (lift_lt.mpr Invariants.aleph0_lt_boundingNumber :
        lift.{u} ℵ₀ < lift.{u} Invariants.boundingNumber)) hlo
  have hwide (x : I × ℕ) : ℵ₀ < rowArray k x := by
    rcases x with ⟨i,_|n⟩
    · exact (hk i).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hk i).trans_lt (lt_finStep_succ _ _)
  let T := range e ×ˢ (univ : Set ℕ)
  have hT : #T ≤ ℵ₀ :=
    le_aleph0_iff_set_countable.mpr ((countable_range e).prod countable_univ)
  have ht : K.Eventually fun i => ∀ n, r i n ∈ T :=
    (Ideal.finiteSet ℕ).eventually_of_forall fun m n => ⟨mem_range_self _,mem_univ _⟩
  exact Or.inr ⟨b,V,f,h,fun d => (raw_height_iff hk hp (h.ultra d) _ _).mp (h.realises d),
    θ,χ,hθ,v,hlo,hhi,hc,hχ,hm,hf,hco,fun S hS =>
      ⟨h.captures le_rfl hwide hT ht S hS,
        fun _ hξ => h.singulars hwide hT ht hc' hχ hf hco hξ S hS⟩⟩

end InfinitaryCombinatorics.PCF

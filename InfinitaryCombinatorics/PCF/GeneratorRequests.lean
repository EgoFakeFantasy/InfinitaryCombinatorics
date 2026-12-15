import InfinitaryCombinatorics.PCF.ClosedSmooth

/-!
# An extra spectral label chosen after the two history parameters

For a fixed family of sections V, agreement of two members is stable
under every coordinate determined on V. If all members are simultaneous
least cuts, this agreement set is also closed. To make it a generator
at an additional label τ, we require closure under just one operation.
No bound on the number of candidates for τ is needed.

This is a step toward Jech, *Singular cardinals and the PCF theory*,
Theorem 9.5. Transitivity here concerns members of the original product,
not arbitrary elements of the spectrum of a generator.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {δ τ : Cardinal.{u}}
  {J : I → Ideal I}
  {s : ∀ j, PointwiseStrictScale (frame a (J j)) (length (a j))}
  {V : Set (Section a)} {x y : Section a}

/-- The supports a generator for the external label must respect are
those determined on V, not supports indexed by all of pcf(a). -/
def CutExtension (V : Set (Section a)) (τ : Cardinal.{u}) : Prop :=
  ∃ T, Generates a τ T ∧ pcfClosure a T = T ∧ ∀ i ∈ T, determined V i ⊆ T

/-- An agreement set of two simultaneous least cuts is closed. -/
theorem agreement_closed (hr : ∀ i, (a i).IsRegular)
    (hJ : ∀ i T, OnSupport a T (a i) → ¬ (J i).Small (· ∈ T))
    (hx : ∀ j, LeastAt s j (x j) x) (hy : ∀ j, LeastAt s j (y j) y) :
    pcfClosure a {i | x i = y i} = {i | x i = y i} := by
  refine Subset.antisymm ?_ (subset_pcfClosure hr _)
  exact fun i hi => (hx i).eq_of_agree (hy i) (hJ i _ hi) (fun _ h => h)

/-- The first operation reads the new cut modulo its local ideal.
For every possible readout choose one matching member of V, if there
is one. The single bound on these representatives makes their
agreement with the actual cut small at the successor threshold. -/
theorem cut_extension_request (hr : ∀ i, (a i).IsRegular)
    (hd : δ.IsRegular) (hi : #I < δ) (hp : ∀ i, δ < a i)
    (hJ : ∀ i T, OnSupport a T (a i) → ¬ (J i).Small (· ∈ T))
    (hv : ∀ c ∈ V, ∀ i, LeastAt s i (c i) c)
    (hτ : Possible a τ) :
    ∃ G : Section a → Section a, ∀ (r : Point δ → Section a) (c : Section a),
      (∀ i, ContinuousCut (fun t => r t i) (c i)) →
      (∃ t₀, ∀ t ≥ t₀, ∀ i, G (r t) i < c i) →
      c ∈ V → CutExtension V τ := by
  classical
  have hprog (i) := hi.trans (hp i)
  obtain ⟨i,h⟩ := hτ.lower hr
  obtain ⟨A,hA⟩ := progressive_generator hr hprog hτ
  let K := (belowIdeal a τ).localize (· ∈ A)
  obtain ⟨sc⟩ : Nonempty (PointwiseStrictScale (frame a K) (length τ)) :=
    (carries_iff hr hprog hτ.1 _).mpr hA.small
  obtain ⟨e,F,he⟩ := read_continuous_cut hd hi hτ.1 ((hp i).trans_le h) sc
  let pick (z : Point τ) := if h : ∃ x ∈ V, K.Eventually (fun j => e z j = x j)
    then h.choose else e z
  obtain ⟨g,hg⟩ := progressive_directed hr hprog (Order.succ τ) _
    ((mk_ord_toType _).trans_lt (Order.lt_succ τ)) pick
  refine ⟨fun v j => max (F v j) (g j),?_⟩
  rintro r c hc ⟨t₀,hc'⟩ hcv
  obtain ⟨z,hz⟩ := he r c hc
    ⟨t₀,fun t ht j => (le_max_left _ _).trans_lt (hc' t ht j)⟩
  have hmatch : pick z ∈ V ∧ K.Eventually (fun j => e z j = pick z j) := by
    let h : ∃ x ∈ V, K.Eventually (fun j => e z j = x j) := ⟨c,hcv,hz⟩
    unfold pick
    rw [dif_pos h]
    exact h.choose_spec
  refine ⟨{j | pick z j = c j},hA.replace ?_ ?_,
    agreement_closed hr hJ (hv _ hmatch.1) (hv _ hcv),
    fun j hj k hk => hk _ hmatch.1 _ hcv hj⟩
  · apply (belowIdeal a τ).subset_small (K.eventually_and hmatch.2 hz)
    exact fun j hj => ⟨fun h' => hj.2 (h'.1.symm.trans h'.2),hj.1⟩
  apply (belowIdeal a _).subset_small (hg z)
  intro j hj h'
  exact ((le_max_right _ _).trans_lt (hc' t₀ le_rfl j)).not_ge
    ((show pick z j = c j from hj).symm.le.trans h'.1)

/-- A single operation suffices for the extension problem at every
possible label. If the conclusion is false, choose one failed label
before building the history and request closure only for that label. -/
theorem all_cut_extensions_request (hr : ∀ i, (a i).IsRegular)
    (hd : δ.IsRegular) (hi : #I < δ) (hp : ∀ i, δ < a i)
    (hJ : ∀ i T, OnSupport a T (a i) → ¬ (J i).Small (· ∈ T))
    (hv : ∀ c ∈ V, ∀ i, LeastAt s i (c i) c) :
    ∃ G : Section a → Section a, ∀ (r : Point δ → Section a) (c : Section a),
      (∀ i, ContinuousCut (fun t => r t i) (c i)) →
      (∃ t₀, ∀ t ≥ t₀, ∀ i, G (r t) i < c i) →
      c ∈ V → ∀ τ, Possible a τ → CutExtension V τ := by
  by_cases h : ∀ τ, Possible a τ → CutExtension V τ
  · exact ⟨id,fun _ _ _ _ _ => h⟩
  push Not at h
  obtain ⟨τ,hτ,hno⟩ := h
  obtain ⟨G,hG⟩ := cut_extension_request hr hd hi hp hJ hv hτ
  exact ⟨G,fun r c hc hcl hcv => (hno (hG r c hc hcl hcv)).elim⟩

end InfinitaryCombinatorics.PCF

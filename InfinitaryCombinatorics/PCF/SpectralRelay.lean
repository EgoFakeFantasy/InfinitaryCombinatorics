import InfinitaryCombinatorics.PCF.SpectralLightReserve

/-!
# One-step incidence over previously represented ranks

No product on the new label list is assumed progressive. In
particular the old and the new lists need not have the same width.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

/-- Whenever an actual restriction carries a new rank it already
carries an incident old one. -/
def SpectralRelay (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (d : Y → Cardinal.{u}) (C : Y → Set X) : Prop :=
  ∀ y S, OnSupport a S (d y) → ∃ x ∈ C y, OnSupport a S (b x)

/-- A row determined by a pair of sections of the original product.
Keep an old rank when the second section beats the first somewhere
on a support of that rank. -/
def relayRow (a : I → Cardinal.{u}) (b : X → Cardinal.{u}) (G : X → Set I)
    (P : Set X) (T : Set I) (g z : Section a) : Set I :=
  {i ∈ T | ∃ x ∈ P, OnSupport a {j | g j < z j} (b x) ∧ i ∈ G x}

/-- Generation uses the particular restriction outside the candidate
row; a global representation of the new rank would not suffice. -/
theorem SpectralRelay.generates (h : SpectralRelay a b d C)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (gen : ∀ x, Generates a (b x) (G x))
    {y : Y} (ht : Generates a (d y) T)
    {g z : Section a}
    (high : ((belowIdeal a (d y)).localize (· ∈ T)).Eventually fun i => g i < z i) :
    Generates a (d y) (relayRow a b G (C y) T g z) := by
  let V := relayRow a b G (C y) T g z
  apply generator_of_ultra hr hp ((belowIdeal a _).subset_small ht.small
    (show V ⊆ T from fun _ p => p.1))
  intro U hu hc miss
  have p : OnSupport a {i ∈ T | g i < z i ∧ i ∉ V} (d y) := by
    refine ⟨U,hu,fun bad => ultra_generator hr hp ht hu hc ?_,hc⟩
    apply U.subset_small (U.union_small (U.union_small miss bad)
      (positive_threshold a hu hc le_rfl _ high))
    intro i hi
    apply or_iff_not_imp_right.mpr
    intro m
    exact or_iff_not_imp_left.mpr fun e => ⟨hi,not_not.mp fun l => m ⟨l,hi⟩,e⟩
  obtain ⟨x,hx,hit⟩ := h _ _ p
  have q := hit.mono (show {i ∈ T | g i < z i ∧ i ∉ V} ⊆ {i | g i < z i}
    from fun _ p => p.2.1)
  exact (gen x).not_on_compl hr hp
    (hit.mono fun i p e => p.2.2 ⟨p.1,x,hx,q,e⟩)

end InfinitaryCombinatorics.PCF

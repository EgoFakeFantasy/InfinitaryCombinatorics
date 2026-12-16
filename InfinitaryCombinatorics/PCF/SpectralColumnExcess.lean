import InfinitaryCombinatorics.PCF.SpectralLocalTransfer

/-!
# Excess incidence outside a spectral test

Only rows belonging to the spectrum of the test count, and their load
inside the test can be arbitrary. At a coordinate outside the test, one
exceptional column is charged if the load reaches the raw regular there.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X D : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : D → Cardinal.{u}} {δ θ : Cardinal.{u}} {G : X → Set I} {T : D → Set I}

/-- The rows tested on S which use column i. -/
def spectralColumn (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (G : X → Set I) (S : Set I) (i : I) : Set X :=
  {x | OnSupport a S (b x) ∧ i ∈ G x}

/-- An overloaded column is exceptional only outside the test. -/
def spectralExcess (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (G : X → Set I) (S : Set I) : Set I :=
  {i | i ∉ S ∧ a i ≤ #(spectralColumn a b G S i)}

theorem spectralColumn.bound (hr : ∀ i, (a i).IsRegular)
    (b : X → Cardinal.{u}) (G : X → Set I) (S : Set I)
    (v : X → Section a) :
    ∃ f : Section a, ∀ i, i ∉ S → i ∉ spectralExcess a b G S →
      ∀ x ∈ spectralColumn a b G S i, v x i < f i := by
  classical
  have aux (i : I) : ∃ z : Point (a i), i ∉ S → i ∉ spectralExcess a b G S →
      ∀ x ∈ spectralColumn a b G S i, v x i < z := by
    by_cases h : #(spectralColumn a b G S i) < a i
    · obtain ⟨z,hz⟩ := strict_bound (hr i) h
        (fun x : spectralColumn a b G S i => v x.val i)
      exact ⟨z,fun _ _ x hx => hz ⟨x,hx⟩⟩
    exact ⟨Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩,fun hi hn =>
      (hn ⟨hi,le_of_not_gt h⟩).elim⟩
  choose f hf using aux
  exact ⟨f,hf⟩

/-- Restrict to an unsplit subtest on which every relevant label
shares the same local equivalence class. -/
theorem Generates.agreement_subtest (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) {S : Set I} (hg : Generates a θ S)
    {c e : Section a}
    (agree : ((belowIdeal a θ).localize (· ∈ S)).Eventually (fun i => e i = c i)) :
    ∃ U ⊆ S, Generates a θ U ∧ ∀ ν, OnSupport a U ν →
      ∀ V, Generates a ν V →
       ((belowIdeal a ν).localize (· ∈ V)).Eventually (fun i => e i = c i) := by
  let W := {i ∈ S | e i = c i}
  have gw : Generates a θ W :=
    hg.replace ((belowIdeal a θ).subset_small agree fun _ h =>
      ⟨fun h' => h.2 ⟨h.1,h'⟩,h.1⟩) ((belowIdeal a _).subset_small hg.small fun _ h => h.1)
  obtain ⟨U,⟨sub,gen⟩,ok⟩ := gw.unsplit_subset hr hp
  refine ⟨U,fun _ hi => (sub hi).1,gen,fun ν ho V hv => ?_⟩
  by_contra hn
  have off : OnSupport a {i | e i ≠ c i} ν :=
    (support_test hr hp (T := {i | e i ≠ c i}) hv).mpr hn
  exact ok _ ho (off.mono fun i (ne : e i ≠ c i) hi => ne (sub hi).2)

end InfinitaryCombinatorics.PCF

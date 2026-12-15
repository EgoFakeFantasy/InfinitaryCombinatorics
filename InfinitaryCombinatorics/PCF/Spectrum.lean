import InfinitaryCombinatorics.PCF.Generators

/-! The spectrum has a maximum and can itself be indexed in Type u.
Use subsets as codes. The defining property of a code is a jump in
the filtration, so a code cannot denote two different cardinals. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {θ μ : Cardinal.{u}}

def Jump (a : I → Cardinal.{u}) (S : Set I) (θ : Cardinal.{u}) : Prop :=
  ¬ (belowIdeal a θ).Small (· ∈ S) ∧ (belowIdeal a (Order.succ θ)).Small (· ∈ S)

theorem Jump.le {S : Set I} (h : Jump a S θ) (k : Jump a S μ) : θ ≤ μ :=
  le_of_not_gt fun hlt => h.1 (below_mono a (Order.succ_le_of_lt hlt) S.Mem k.2)

theorem Jump.unique {S : Set I} (h : Jump a S θ) (k : Jump a S μ) : θ = μ :=
  le_antisymm (h.le k) (k.le h)

theorem Jump.possible {S : Set I} (h : Jump a S θ) (hr : ∀ i, (a i).IsRegular) :
    Possible a θ := by
  by_contra hn
  have hs := h.2
  rw [no_jump_indexed hr hn] at hs
  exact h.1 hs

section
variable [Infinite I] (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, 2 ^ #I < a i)
include hr hp

theorem possible_iff_jump : Possible a θ ↔ ∃ S, Jump a S θ := by
  constructor
  · intro h
    obtain ⟨S, hg, hn, _⟩ := generator_indexed hr hp h
    refine ⟨S, hn, (hg S).mpr ?_⟩
    rw [diff_self]
    exact (belowIdeal a θ).empty_small
  · rintro ⟨S, hs⟩
    exact hs.possible hr

/-- A same-universe enumeration, with repetition allowed, and a family
of generators on precisely that domain. -/
theorem spectrum_enumeration :
    ∃ (k : Set I → Cardinal.{u}) (b : Set I → Set I),
      (∀ θ, Possible a θ ↔ θ ∈ range k) ∧
      ∀ S, Generates a (k S) (b S) ∧ ¬ (belowIdeal a (k S)).Small (· ∈ b S) := by
  classical
  let i := Classical.choice (inferInstance : Nonempty I)
  let k := fun S => if h : ∃ θ, Jump a S θ then Classical.choose h else a i
  have hk (S) : Possible a (k S) := by
    unfold k
    split
    · exact (Classical.choose_spec ‹∃ θ, Jump a S θ›).possible hr
    · exact possible_coordinate a hr i
  obtain ⟨b, hb⟩ := generators_for hr hp k
  refine ⟨k, b, fun θ => ⟨fun h => ?_, ?_⟩, fun S => ⟨(hb S).1, (hb S).2.mp (hk S)⟩⟩
  · obtain ⟨S, hs⟩ := (possible_iff_jump hr hp).mp h
    have he : ∃ μ, Jump a S μ := ⟨θ, hs⟩
    exact ⟨S, (dif_pos he).trans ((Classical.choose_spec he).unique hs)⟩
  · rintro ⟨S, rfl⟩
    exact hk S

end

section
variable (hr : ∀ i, (a i).IsRegular)
include hr

/-- Extend the union of all lower ideals. Its ultrafilter cofinality
cannot lie strictly below another spectral value, since the scale
would then have a strict upper bound. -/
theorem maximum_of_directed [Nonempty I]
    (hd : ∀ κ, (frame a (belowIdeal a κ)).PointwiseStrictDirectedBelow κ) :
    ∃ μ, Possible a μ ∧ ∀ θ, Possible a θ → θ ≤ μ := by
  let i := Classical.choice (inferInstance : Nonempty I)
  let K : Ideal I := {
    Small := fun S => ∃ θ, Possible a θ ∧ (belowIdeal a θ).Small S
    empty_small := ⟨_, possible_coordinate a hr i, (belowIdeal a _).empty_small⟩
    subset_small := by
      rintro _ _ ⟨θ, hθ, hs⟩ h
      exact ⟨θ, hθ, (belowIdeal a θ).subset_small hs h⟩
    union_small := by
      rintro S T ⟨θ, hθ, hs⟩ ⟨μ, hμ, ht⟩
      rcases le_total θ μ with h | h
      · exact ⟨μ, hμ, (belowIdeal a μ).union_small (below_mono a h _ hs) ht⟩
      · exact ⟨θ, hθ, (belowIdeal a θ).union_small hs (below_mono a h _ ht)⟩ }
  have hk : K.IsProper := by
    rintro ⟨θ, hθ, hs⟩
    exact threshold_proper a hθ le_rfl hs
  obtain ⟨U, hu, hle, _⟩ := (SetIdeal.positive_iff_ultra K univ).mp hk
  obtain ⟨μ, hm, ht⟩ := ultra_tcf_indexed hr hu
  refine ⟨μ, ⟨hm, U, hu, ht⟩, fun θ hθ => le_of_not_gt fun hlt => ?_⟩
  obtain ⟨s⟩ := ht.hasScaleWitness
  obtain ⟨g, hg⟩ := hd θ _ ((mk_length_level μ).trans_lt hlt) s.seq
  exact not_cofinal_of_bound hu s.cofinal (g := g) fun α => hle _ ⟨θ, hθ, hg α⟩

end

variable [Infinite I] (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, 2 ^ #I < a i)
include hr hp

theorem maximum_possible :
    ∃ μ, Possible a μ ∧ ∀ θ, Possible a θ → θ ≤ μ :=
  maximum_of_directed hr (directed_indexed hr hp)

end InfinitaryCombinatorics.PCF

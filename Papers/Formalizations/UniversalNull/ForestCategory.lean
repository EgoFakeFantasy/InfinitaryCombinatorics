import Formalizations.UniversalNull.DiagonalDensity
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.Lemmas

/-! Passage from placement for basic open conditions to placement for
Borel requirements. The category quantifier precedes the measure quantifier. -/
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.DiagonalDensity

open Set Filter
variable {X Ω G ι τ : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {C : ι → Set Ω} {A : τ → ι → Set X} {T : G → X → X} {S : G → Ω → Ω}
  {P : Set (Set X)} {H : Set Ω}

/-- A finite-condition hypothesis. It involves no random sections,
Borel decisions, invariant events, or quantification over null sets. -/
def BasicPlacement (P : Set (Set X)) (C : ι → Set Ω) (A : τ → ι → Set X)
    (T : G → X → X) (S : G → Ω → Ω) (H : Set Ω) : Prop :=
  ∀ q ∈ P, ∃ (n : ℕ) (d : Fin n → ι) (t : Fin n → τ),
    (⋃ i, C (d i)) = H ∧ Pairwise (fun i j => Disjoint (C (d i)) (C (d j))) ∧
    (∀ i, (A (t i) (d i)).Nonempty) ∧
    ∀ V : Fin n → Set X, (∀ i, V i ∈ P) → (∀ i, V i ⊆ A (t i) (d i)) →
      ∃ g : Fin n → G, (∀ i, ∀ y ∈ C (d i), S (g i) y = y) ∧
        (q ∩ ⋂ i, T (g i) ⁻¹' V i).Nonempty

private theorem basic_inside
    (dense : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ q ∈ P, q ⊆ U)
    {V W : Set X} (hv : MeasurableSet V) (hw : IsOpen W) (sub : V ⊆ W)
    (pos : ∃ᶠ x in residual X, x ∈ V) :
    ∃ q ∈ P, q ⊆ W ∧ ∀ᶠ x in residual X, x ∈ q → x ∈ V := by
  obtain ⟨U, ho, same⟩ := hv.residualEq_isOpen
  have eq := Filter.eventuallyEqSet_iff.mp same
  obtain ⟨x, hx, hx'⟩ := (pos.and_eventually eq).exists
  obtain ⟨q, hq, inc⟩ := dense _ (ho.inter hw) ⟨x, hx'.mp hx, sub hx⟩
  exact ⟨q, hq, inc.trans inter_subset_right,
    eq.mono fun _ h hy => h.mpr (inc hy).1⟩

theorem placement_of_basis [BaireSpace X]
    (op : ∀ q ∈ P, IsOpen q)
    (dense : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ q ∈ P, q ⊆ U)
    (labels : ∀ t c, IsOpen (A t c))
    (ct : ∀ g, Continuous (T g)) (ot : ∀ g, IsOpenMap (T g))
    (basic : BasicPlacement P C A T S H) :
    Placement (residual X) C A T S H := by
  intro Q mq pos
  obtain ⟨q, hq, _, under⟩ := basic_inside dense mq isOpen_univ (subset_univ _) pos
  obtain ⟨n, d, t, cov, dis, nonempty, glue⟩ := basic q hq
  refine ⟨n, d, t, cov, dis, fun i =>
    not_isMeagre_of_isOpen (labels _ _) (nonempty i), ?_⟩
  intro V mv sub big
  choose W hw inc refineV using
    fun i => basic_inside dense (mv i) (labels _ _) (sub i) (big i)
  obtain ⟨g, fix, hit⟩ := glue W hw inc
  have openHit := (op q hq).inter (isOpen_iInter_of_finite fun i =>
    (op _ (hw i)).preimage (ct (g i)))
  have often : ∃ᶠ x in residual X, x ∈ q ∩ ⋂ i, T (g i) ⁻¹' W i :=
    not_isMeagre_of_isOpen openHit hit
  have pull (i : Fin n) := (tendsto_residual_of_isOpenMap (ct (g i)) (ot (g i))).eventually
    (refineV i)
  refine ⟨g, fix, ?_⟩
  exact (often.and_eventually (under.and (eventually_countable_forall.mpr pull))).mono
    fun _ h => ⟨h.2.1 h.1.1, fun i => h.2.2 i (mem_iInter.mp h.1.2 i)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.DiagonalDensity

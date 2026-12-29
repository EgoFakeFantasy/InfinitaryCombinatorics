import InfinitaryCombinatorics.MAD.ModuloUltrafilter
import InfinitaryCombinatorics.MAD.ClosedGDeltaChain
import InfinitaryCombinatorics.MAD.ActiveGenerators
import InfinitaryCombinatorics.MAD.FiniteNetConvergence
import InfinitaryCombinatorics.Filters.Blass

/-!
# Positive choices inside dense countably compact unions of closed Gδ sets

The pieces may overlap. For an arbitrary map one must allow the
alternative of a positive fiber. For finite-to-one maps this alternative
is impossible. All positivity tests use the entire generated ideal.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal FreeUltra

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {C : ℕ → Set ℕ}
  {Y : Set ℕ} {p : ℕ → ℕ} {F : Set FreeUltra}

/-- A point with positive preimages can be replaced by a positive
set whose entire image shadow is contained in the chosen piece. -/
theorem positive_shadow_of_cluster (hj : Admissible J) (hp : PositivePseudointersections J)
    (hf : IsClosed F) (hg : IsGδ F)
    {q : FreeUltra} (inside : q ∈ F) (hit : ∀ V ∈ q.val, Positive J (Y ∩ p ⁻¹' V)) :
    ∃ Z ⊆ Y, Positive J Z ∧ shadow (p '' Z) ⊆ F := by
  obtain ⟨D,dec,rfl⟩ := closed_gdelta_chain hf hg
  have anti : Antitone (fun n => Y ∩ p ⁻¹' D n) :=
    fun _ _ le => inter_subset_inter Subset.rfl (preimage_mono (dec le))
  obtain ⟨R,pos,almost⟩ := hp _ anti (fun n => hit _ (inside n))
  refine ⟨R ∩ Y,inter_subset_right,?_,shadow_subset_chainLocus.mpr ?_⟩
  · intro small
    apply pos
    apply J.subset_small (J.union_small small (hj.finite_small (almost 0)))
    exact fun x m => (em (x ∈ Y)).imp (fun s => ⟨m,s⟩) (fun s => ⟨m,fun a => s a.1⟩)
  apply (chainPIdeal_small _ _).mpr
  intro n
  apply ((almost n).image p).subset
  rintro _ ⟨⟨x,hx,rfl⟩,miss⟩
  exact ⟨x,⟨hx.1,fun h => miss h.2⟩,rfl⟩

variable {ι : Type*} {D : ι → Set FreeUltra}

/-- A finite-to-one restriction is needed only when all the fibers
are small for the generated ideal. -/
theorem ADMod.select_closed_gdelta (ha : ADMod (blockWidth C) A)
    (hd : Dense (⋃ i, D i)) (hc : IsCountablyCompact (⋃ i, D i))
    (cl : ∀ i, IsClosed (D i)) (gd : ∀ i, IsGδ (D i))
    (p : ℕ → ℕ) (pos : Positive (generatedMod (blockWidth C) A) Y)
    (fibers : ∀ b, (generatedMod (blockWidth C) A).Small (· ∈ (Y ∩ p ⁻¹' {b} : Set ℕ))) :
    ∃ i, ∃ Z ⊆ Y, Positive (generatedMod (blockWidth C) A) Z ∧ shadow (p '' Z) ⊆ D i := by
  have dense (s : Set ℕ) (inf : s.Infinite) :
      ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ ⋃ i, D i := by
    obtain ⟨t,sub,many,i,inc⟩ := dense_iUnion_shadow hd cl gd s inf
    exact ⟨t,sub,many,inc.trans (subset_iUnion D i)⟩
  obtain ⟨q,inU,hits⟩ := ha.width_cluster_in_remainder hc dense p pos fibers
  obtain ⟨i,hi⟩ := mem_iUnion.mp inU
  have proper : (generatedMod (blockWidth C) A).IsProper :=
    fun sm => pos ((generatedMod (blockWidth C) A).subset_small sm fun _ _ => trivial)
  have hj := blockWidth_admissible (C := C) (fun sm => proper (le_generatedMod _ A _ sm))
  exact ⟨i,positive_shadow_of_cluster (generatedMod_admissible hj proper)
    (ha.generatedMod_pPlus hj (blockWidth_fsigma_any C).positivePseudointersections)
    (cl i) (gd i) hi hits⟩

theorem ADMod.fiber_or_closed_gdelta (ha : ADMod (blockWidth C) A)
    (hd : Dense (⋃ i, D i)) (hc : IsCountablyCompact (⋃ i, D i))
    (cl : ∀ i, IsClosed (D i)) (gd : ∀ i, IsGδ (D i))
    (p : ℕ → ℕ) (pos : Positive (generatedMod (blockWidth C) A) Y) :
    (∃ b, Positive (generatedMod (blockWidth C) A) (Y ∩ p ⁻¹' {b})) ∨
    ∃ i, ∃ Z ⊆ Y, Positive (generatedMod (blockWidth C) A) Z ∧ shadow (p '' Z) ⊆ D i := by
  by_cases hit : ∃ b, Positive (generatedMod (blockWidth C) A) (Y ∩ p ⁻¹' {b})
  · exact Or.inl hit
  exact Or.inr (ha.select_closed_gdelta hd hc cl gd p pos
    (fun b => Classical.byContradiction fun h => hit ⟨b,h⟩))

theorem select_width_closed_gdelta (ha : ADFamily A)
    (hd : Dense (⋃ i, D i)) (hc : IsCountablyCompact (⋃ i, D i))
    (cl : ∀ i, IsClosed (D i)) (gd : ∀ i, IsGδ (D i))
    (hp : FiniteToOne p) (pos : Positive (generatedMod (blockWidth C) A) Y) :
    ∃ i, ∃ Z ⊆ Y, Positive (generatedMod (blockWidth C) A) Z ∧ shadow (p '' Z) ⊆ D i := by
  have proper : (blockWidth C).IsProper := fun sm =>
    pos (le_generatedMod _ _ _ ((blockWidth C).subset_small sm fun _ _ => trivial))
  have hj := blockWidth_admissible proper
  rw [← generatedMod_active (blockWidth C) A] at pos ⊢
  apply (adMod_active hj ha).select_closed_gdelta hd hc cl gd p pos
  intro b
  exact le_generatedMod _ _ _ (hj.finite_small ((hp _ (finite_singleton b)).subset inter_subset_right))

theorem select_ordinary_closed_gdelta (ha : ADFamily A)
    (hd : Dense (⋃ i, D i)) (hc : IsCountablyCompact (⋃ i, D i))
    (cl : ∀ i, IsClosed (D i)) (gd : ∀ i, IsGδ (D i))
    (hp : FiniteToOne p) (pos : Positive (generatedIdeal A) Y) :
    ∃ i, ∃ Z ⊆ Y, Positive (generatedIdeal A) Z ∧ shadow (p '' Z) ⊆ D i := by
  rw [← generatedMod_fin,← blockWidth_univ] at pos ⊢
  exact select_width_closed_gdelta ha hd hc cl gd hp pos

end InfinitaryCombinatorics.MADTheory

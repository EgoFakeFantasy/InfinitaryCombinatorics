import InfinitaryCombinatorics.MAD.PositiveKernelTest

/-!
# Traces of a family hitting every positive refinement

The hitting assumption forces a nonempty closed kernel. On a further
positive refinement all nonempty relatively open parts of this kernel
fail every uniform block bound, even on sets positive only for the base
ideal. When the traces themselves lie in the generated ideal, their
finite supports also let us avoid any prescribed countable list of traces.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal SetIdeal.BlockPresentation TopologicalSpace

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Z : Set ℕ}
  {X : Type} {D : X → Set ℕ}

/-- A closed kernel with unbounded block tests on every positive subset
of one fixed refinement. No regularity of the parameter map is needed. -/
theorem ADMod.exists_rich_traces [TopologicalSpace X] [SecondCountableTopology X]
    {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}
    (ha : ADMod J A) (h : BlockPresentation J C B) (hj : Admissible J)
    (hz : Positive (generatedMod J A) Z)
    (hit : ∀ W ⊆ Z, Positive (generatedMod J A) W → ∃ x, Positive J (W ∩ D x)) :
    ∃ (Y : Set ℕ) (F : Set X), Y ⊆ Z ∧ Positive (generatedMod J A) Y ∧
      IsClosed F ∧ F.Nonempty ∧ ∀ U : Set F, IsOpen U → U.Nonempty →
        ∀ W ⊆ Y, Positive J W → ¬ Bounded C B (fun p : F => D p.val) U W := by
  have proper : (generatedMod J A).IsProper :=
    fun t => hz ((generatedMod J A).subset_small t fun _ _ => trivial)
  have hp := h.fsigma.positivePseudointersections
  obtain ⟨T,sub,pos,F,hF,out,good⟩ := exists_positive_open_kernel
    (generatedMod_admissible hj proper) (ha.generatedMod_pPlus hj hp)
    (Bounded C B D) (fun s => h.restrict_almost hj s) (fun s => restrict_parameters s) hz
  have ne : F.Nonempty := by
    obtain ⟨p,large⟩ := hit T sub pos
    refine ⟨p,?_⟩
    by_contra m
    obtain ⟨k,hk⟩ := out p m
    apply large
    rw [inter_comm]
    exact (h.small _).mpr ⟨k,hk p rfl⟩
  have localGood : ∀ U : Set F, IsOpen U → U.Nonempty → ∀ W ⊆ T,
      Positive (generatedMod J A) W → ¬ Bounded C B (fun p : F => D p.val) U W := by
    intro U hu nu W w pw b
    obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨p,hp⟩ := nu
    obtain ⟨k,hk⟩ := b
    exact good V hv ⟨p.val,p.property,hp⟩ W w pw
      ⟨k,fun r hr => hk ⟨r,hr.1⟩ hr.2⟩
  obtain ⟨Y,y,py,all⟩ := ha.shrink_bad hj hp pos (Bounded C B (fun p : F => D p.val))
    (fun s => h.restrict_domain s) (fun s => restrict_parameters s)
    localGood (fun U hu nu => ha.countable_bounded_traces h hj (localGood U hu nu))
  exact ⟨Y,F,y.trans sub,py,hF,ne,all⟩

/-- Infinitely many distinct generators have positive traces on Z and
meet every prescribed trace only in a J-small set there. -/
theorem ADMod.exists_many_traces (ha : ADMod J A) (hj : Admissible J)
    (hp : PositivePseudointersections J) (hz : Positive (generatedMod J A) Z)
    (hs : ∀ x, (generatedMod J A).Small (· ∈ (D x ∩ Z : Set ℕ)))
    (hit : ∀ W ⊆ Z, Positive (generatedMod J A) W → ∃ x, Positive J (W ∩ D x))
    {H : Set (Set ℕ)} (hc : H.Countable)
    (small : ∀ d ∈ H, (generatedMod J A).Small (· ∈ (d ∩ Z : Set ℕ))) :
    ∃ f : ℕ → Set ℕ, Function.Injective f ∧ (∀ i, f i ∈ A) ∧
      (∀ i, Positive J (Z ∩ f i)) ∧
      ∀ i, ∀ d ∈ H, J.Small (· ∈ (f i ∩ d ∩ Z : Set ℕ)) := by
  let E := ⋃ d ∈ H, supportMod J A (d ∩ Z)
  have count : E.Countable := hc.biUnion fun d hd =>
    (ha.supportMod_finite (s := d ∩ Z) (small d hd)).countable
  have many : (supportMod J A Z \ E).Infinite := by
    intro fin
    have few : (supportMod J A Z).Countable :=
      (fin.countable.union count).mono fun _ m => or_iff_not_imp_right.mpr fun hn => ⟨m,hn⟩
    obtain ⟨W,sub,pos,thin⟩ := refine_generated_positive_of_countable ha hj hp hz few
      (fun _ m => m.1)
    obtain ⟨x,large⟩ := hit W sub pos
    have sm : (generatedMod J A).Small (· ∈ (W ∩ D x : Set ℕ)) :=
      (generatedMod J A).subset_small (hs x) fun _ m => ⟨m.2,sub m.1⟩
    apply large
    apply J.subset_small (ha.supportMod_covers (s := W ∩ D x) sm)
    intro n hn
    refine ⟨hn,?_⟩
    rintro ⟨a,m,_⟩
    have mem : a ∈ supportMod J A Z :=
      ⟨m.1,fun t => m.2 (J.subset_small t fun _ h => ⟨sub h.1.1,h.2⟩)⟩
    exact m.2 (hj.finite_small ((thin a mem).subset fun _ h => ⟨h.1.1,h.2⟩))
  let e : ℕ ↪ (supportMod J A Z \ E : Set (Set ℕ)) := many.natEmbedding _
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,
    fun i => (e i).property.1.1,fun i => (e i).property.1.2,?_⟩
  intro i d hd
  by_contra large
  apply (e i).property.2
  refine mem_iUnion₂.mpr ⟨d,hd,(e i).property.1.1,?_⟩
  exact fun t => large (J.subset_small t fun _ m => ⟨⟨m.1.2,m.2⟩,m.1.1⟩)

end InfinitaryCombinatorics.MADTheory

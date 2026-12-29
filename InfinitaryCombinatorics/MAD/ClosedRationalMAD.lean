import InfinitaryCombinatorics.MAD.CantorOrientation
import InfinitaryCombinatorics.MAD.CantorRationals
import InfinitaryCombinatorics.MAD.ClosedCrowdedMAD

/-!
# A relatively closed copy of the rationals

The closure is taken inside the given family of Cantor codes.
A witness family with small traces and positive hits already suffices.
Maximality is needed only for the final application to the generators.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Topology SetIdeal

theorem homeomorph_rat_of_countable_crowded {X : Type} [TopologicalSpace X]
    {f : X → ℕ → Bool} (hf : IsEmbedding f) {W : Set X}
    (hc : W.Countable) (hn : W.Nonempty) (hp : Preperfect W) :
    Nonempty (W ≃ₜ ℚ) := by
  have : Countable W := hc.to_subtype
  have : Nonempty W := hn.to_subtype
  have crowded (x : W) (U : Set W) (op : IsOpen U) (m : x ∈ U) :
      ∃ y ∈ U, y ≠ x := by
    obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp op
    obtain ⟨y,⟨hy,mem⟩,ne⟩ := preperfect_iff_nhds.mp hp x.val x.property V (hv.mem_nhds m)
    exact ⟨⟨y,mem⟩,hy,fun e => ne (congrArg Subtype.val e)⟩
  obtain ⟨g,e,both⟩ := orient_cantor (hf.comp IsEmbedding.subtypeVal) crowded
  exact homeomorph_rat_of_oriented e both

variable {J : SetIdeal ℕ} {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}
    {A : Set (Set ℕ)} {Z : Set ℕ}

theorem ADMod.closed_rat_of_hits (ha : ADMod J A)
    (h : BlockPresentation J C B) (hj : Admissible J) (hz : Positive (generatedMod J A) Z)
    {E : Set (ℕ → Bool)}
    (hs : ∀ d ∈ E, (generatedMod J A).Small (· ∈ ({n | d n = true} ∩ Z : Set ℕ)))
    (hit : ∀ Y ⊆ Z, Positive (generatedMod J A) Y →
      ∃ d ∈ E, Positive J (Y ∩ {n | d n = true})) :
    ∃ W : Set E, IsClosed W ∧ Nonempty (W ≃ₜ ℚ) := by
  let D (d : E) := {n | d.val n = true}
  have ho (i : ℕ) : IsOpen {p | i ∈ D p} :=
    (isOpen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply (A := fun _ : ℕ => Bool) i).comp continuous_subtypeVal)
  have fail : ¬ ∀ F : Set E, IsClosed F → BaireSpace F := by
    intro hb
    obtain ⟨Y,y,pos,miss⟩ := ha.avoid_open_traces h hj hb hz ho (fun p => hs _ p.property)
    obtain ⟨d,m,large⟩ := hit Y y pos
    exact large (miss ⟨d,m⟩)
  obtain ⟨W,c,count,ne,perf⟩ := closed_crowded_of_not_completely_baire fail
  exact ⟨W,c,homeomorph_rat_of_countable_crowded IsEmbedding.subtypeVal count ne perf⟩

theorem MaximalMod.closed_rat_adCodes (ha : MaximalMod J A) (hi : A.Infinite)
    (h : BlockPresentation J C B) (hj : Admissible J) :
    ∃ W : Set (adCodes A), IsClosed W ∧ Nonempty (W ≃ₜ ℚ) := by
  classical
  have pos : Positive (generatedMod J A) univ := ha.1.generatedMod_proper hi
  apply ha.1.closed_rat_of_hits h hj pos
  · intro d hd
    rw [inter_univ]
    exact generatedMod_mem J hd
  intro Y _ hy
  obtain ⟨a,mem,large⟩ := ha.2 Y (fun t => hy (le_generatedMod J A _ t))
  let d (i : ℕ) := decide (i ∈ a)
  have read : {i | d i = true} = a := by ext; simp [d]
  refine ⟨d,?_,by rwa [read]⟩
  change {i | d i = true} ∈ A
  rwa [read]

theorem closed_rat_adCodes (ha : MAD A) :
    ∃ W : Set (adCodes A), IsClosed W ∧ Nonempty (W ≃ₜ ℚ) := by
  obtain ⟨W,c,count,ne,perf⟩ := exists_closed_crowded_adCodes ha
  exact ⟨W,c,homeomorph_rat_of_countable_crowded IsEmbedding.subtypeVal count ne perf⟩

end InfinitaryCombinatorics.MADTheory

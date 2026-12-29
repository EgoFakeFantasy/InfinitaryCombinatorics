import InfinitaryCombinatorics.MAD.CompletelyBaire
import InfinitaryCombinatorics.MAD.BlockWidthAvoidance
import InfinitaryCombinatorics.MAD.ModuloClosedRelation

/-!
# Simultaneous avoidance of closed and Fσ relations

Treat the whole closed relation as the parameter space. For an Fσ
relation, add the index of a closed piece as a discrete coordinate.
One application of avoidance then handles every piece, including all
outputs at each parameter.
-/

namespace InfinitaryCombinatorics.MADTheory

open Set TopologicalSpace SetIdeal

variable {X : Type} [TopologicalSpace X]

/-- In a product with a discrete space, a point of a crowded subset is
still an accumulation point in its own slice. -/
theorem ScatteredCountableClosed.prod_discrete (h : ScatteredCountableClosed X)
    (I : Type) [TopologicalSpace I] [DiscreteTopology I] :
    ScatteredCountableClosed (X × I) := by
  intro W closed count ne perf
  obtain ⟨⟨x,i⟩,hx⟩ := ne
  let f (y : X) := (y,i)
  have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  apply h (f ⁻¹' W) (closed.preimage (Continuous.prodMk_left i)) (count.preimage inj) ⟨x,hx⟩
  rw [preperfect_iff_nhds]
  intro y hy U hu
  obtain ⟨V,hvu,op,hyv⟩ := mem_nhds_iff.mp hu
  have ho := op.prod (isOpen_discrete ({i} : Set I))
  obtain ⟨⟨z,j⟩,⟨⟨hz,hj⟩,hw⟩,hne⟩ :=
    preperfect_iff_nhds.mp perf (y,i) hy _ (ho.mem_nhds ⟨hyv,rfl⟩)
  change j = i at hj
  subst j
  exact ⟨z,⟨hvu hz,hw⟩,fun e => hne (congrArg f e)⟩

/-- A discrete index records membership in a particular closed piece,
without requiring a choice of output for any parameter. -/
theorem exists_closed_relation_of_fσ {Y : Type} [TopologicalSpace Y]
    {R : Set (X × Y)} (hr : IsFσSet R) :
    ∃ T : Set ((X × ℕ) × Y), IsClosed T ∧
      ∀ p d, (p,d) ∈ R ↔ ∃ n, ((p,n),d) ∈ T := by
  obtain ⟨F,closed,eq⟩ := hr
  let T := {r : (X × ℕ) × Y | ∀ n, r.1.2 = n → (r.1.1,r.2) ∈ F n}
  refine ⟨T,?_,?_⟩
  · have index : Continuous (fun r : (X × ℕ) × Y => r.1.2) :=
      continuous_snd.comp continuous_fst
    have project : Continuous (fun r : (X × ℕ) × Y => (r.1.1,r.2)) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    unfold T
    rw [ofPred_forall]
    refine isClosed_iInter fun n => isClosed_imp ?_ ?_
    · exact (isOpen_discrete ({n} : Set ℕ)).preimage index
    · exact (closed n).preimage project
  · intro p d
    rw [eq,mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨n,fun m e => (show n = m from e) ▸ hn⟩
    · rintro ⟨n,hn⟩
      exact ⟨n,hn n rfl⟩

variable [SecondCountableTopology X] [MetrizableSpace X]
  {J : SetIdeal ℕ} {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}
  {A : Set (Set ℕ)} {Z : Set ℕ} {R : Set (X × (ℕ → Bool))}

/-- For ideals with a block presentation, all outputs of a closed
relation can be avoided without a cardinal bound on their supports. -/
theorem ADMod.avoid_closed_traces (ha : ADMod J A) (h : BlockPresentation J C B)
    (hj : Admissible J) (hp : ScatteredCountableClosed X)
    (hz : Positive (generatedMod J A) Z) (hr : IsClosed R)
    (hs : ∀ r ∈ R, (generatedMod J A).Small (· ∈ ({n | r.2 n = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ p d, (p,d) ∈ R → J.Small (· ∈ (Y ∩ {n | d n = true} : Set ℕ)) := by
  have hR := (hp.prod_compact (ℕ → Bool)).closed hr
  have hb := ScatteredCountableClosed.iff_closed_baire.mp hR
  let D (r : R) := {n | r.val.2 n = true}
  have out : Continuous (fun r : R => r.val.2) := continuous_snd.comp continuous_subtypeVal
  have op (n : ℕ) : IsOpen {r | n ∈ D r} :=
    (isOpen_discrete ({true} : Set Bool)).preimage ((continuous_apply n).comp out)
  obtain ⟨Y,sub,pos,thin⟩ := ha.avoid_open_traces (D := D) h hj hb hz op (fun r => hs _ r.property)
  exact ⟨Y,sub,pos,fun p d mem => thin ⟨(p,d),mem⟩⟩

/-- One refinement works simultaneously for the countably many closed pieces. -/
theorem ADMod.avoid_fσ_traces (ha : ADMod J A) (h : BlockPresentation J C B)
    (hj : Admissible J) (hp : ScatteredCountableClosed X)
    (hz : Positive (generatedMod J A) Z) (hr : IsFσSet R)
    (hs : ∀ r ∈ R, (generatedMod J A).Small (· ∈ ({n | r.2 n = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ p d, (p,d) ∈ R → J.Small (· ∈ (Y ∩ {n | d n = true} : Set ℕ)) := by
  obtain ⟨T,ht,eq⟩ := exists_closed_relation_of_fσ hr
  obtain ⟨Y,sub,pos,thin⟩ := ha.avoid_closed_traces h hj (hp.prod_discrete ℕ) hz ht
    (fun r m => hs (r.1.1,r.2) ((eq _ _).mpr ⟨r.1.2,m⟩))
  refine ⟨Y,sub,pos,fun p d mem => ?_⟩
  obtain ⟨n,hn⟩ := (eq p d).mp mem
  exact thin (p,n) d hn

theorem avoid_fσ_traces_of_ad (ha : ADFamily A) (h : BlockPresentation J C B)
    (hj : Admissible J) (hp : ScatteredCountableClosed X)
    (hz : Positive (generatedMod J A) Z) (hr : IsFσSet R)
    (hs : ∀ r ∈ R, (generatedMod J A).Small (· ∈ ({n | r.2 n = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ p d, (p,d) ∈ R → J.Small (· ∈ (Y ∩ {n | d n = true} : Set ℕ)) := by
  rw [← generatedMod_active J A] at hz hs ⊢
  exact (adMod_active hj ha).avoid_fσ_traces h hj hp hz hr hs

theorem avoid_closed_traces_of_ad (ha : ADFamily A) (h : BlockPresentation J C B)
    (hj : Admissible J) (hp : ScatteredCountableClosed X)
    (hz : Positive (generatedMod J A) Z) (hr : IsClosed R)
    (hs : ∀ r ∈ R, (generatedMod J A).Small (· ∈ ({n | r.2 n = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ p d, (p,d) ∈ R → J.Small (· ∈ (Y ∩ {n | d n = true} : Set ℕ)) := by
  rw [← generatedMod_active J A] at hz hs ⊢
  exact (adMod_active hj ha).avoid_closed_traces h hj hp hz hr hs

/-- On locally finite families of finite blocks the width bound is
uniform over blocks for each output, and Y is common to all outputs. -/
theorem avoid_block_width_fσ_relation (ha : ADFamily A)
    (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite)
    (hp : ScatteredCountableClosed X)
    (hz : Positive (generatedMod (blockWidth C) A) Z) (hr : IsFσSet R)
    (hs : ∀ r ∈ R, (generatedMod (blockWidth C) A).Small
      (· ∈ ({i | r.2 i = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod (blockWidth C) A) Y ∧
      ∀ p d, (p,d) ∈ R → ∃ k : ℕ, ∀ n, (Y ∩ {i | d i = true} ∩ C n).encard ≤ k := by
  have proper : (blockWidth C).IsProper := fun t =>
    hz (le_generatedMod _ _ _ ((blockWidth C).subset_small t fun _ _ => trivial))
  exact avoid_fσ_traces_of_ad ha (blockWidth_presentation hc hl)
    (blockWidth_admissible proper) hp hz hr hs

theorem avoid_block_width_closed_relation (ha : ADFamily A)
    (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite)
    (hp : ScatteredCountableClosed X)
    (hz : Positive (generatedMod (blockWidth C) A) Z) (hr : IsClosed R)
    (hs : ∀ r ∈ R, (generatedMod (blockWidth C) A).Small
      (· ∈ ({i | r.2 i = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod (blockWidth C) A) Y ∧
      ∀ p d, (p,d) ∈ R → ∃ k : ℕ, ∀ n, (Y ∩ {i | d i = true} ∩ C n).encard ≤ k :=
  avoid_block_width_fσ_relation ha hc hl hp hz
    (isFσSet_iff_isGδ_compl.mpr hr.isOpen_compl.isGδ) hs

end InfinitaryCombinatorics.MADTheory

import Formalizations.PullbackSpectrumMAD.Support

/-! Standard-support return at arbitrary well-founded elementary-system stages.
All semantic transport facts of a stage are explicit. -/
noncomputable section
open Set Cardinal
open scoped Cardinal

namespace PullbackSpectrumMAD
universe u v

/-- Certificate-to-index extraction; no fixed standard family is claimed to survive. -/
theorem indexS_of_standard_certificates {L : Type u} {μ : Cardinal.{u}}
    (hμ : ℵ₀ < μ) (D C : Set L) (hD : #D = μ) (hC : Order.succ μ ≤ #C)
    (Z : C → Set L) (hZ : ∀ a, #(Z a) ≤ ℵ₀) (hZD : ∀ a, Z a ⊆ D)
    (captureConst : Set L → L → Prop)
    (hcert : ∀ a : C, ∀ E : Set L, Z a ⊆ E → captureConst E a)
    (hupper : ∀ E : Set L, ℵ₀ ≤ #E →
      #{a : L | captureConst E a} ≤ spectrumF (#E)) :
    IndexS μ := by
  classical
  let I := Quotient.out ((Order.succ μ) : Cardinal.{u})
  obtain ⟨emb⟩ := (Cardinal.le_def I C).mp ((Cardinal.mk_out _).trans_le hC)
  obtain ⟨M, _, hM⟩ := enlarge_card (θ := (ℵ₀ : Cardinal.{u}))
    (L := D) le_rfl (A := ∅) (by simp) (by rw [hD]; exact hμ.le)
  let z : I → Set D := fun i => (Subtype.val ⁻¹' Z (emb i)) ∪ M
  have hz : SparseSupport z := by
    constructor
    · intro i
      let q : (Subtype.val ⁻¹' Z (emb i) : Set D) → Z (emb i) := fun x =>
        ⟨x.val.val, x.property⟩
      have hq : Function.Injective q := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun x : Z (emb i) => x.val) h))
      have hz1 : #(Subtype.val ⁻¹' Z (emb i) : Set D) ≤ ℵ₀ :=
        (Cardinal.mk_le_of_injective hq).trans (hZ _)
      apply le_antisymm
      · calc
          #(z i) ≤ #(Subtype.val ⁻¹' Z (emb i) : Set D) + #M := Cardinal.mk_union_le _ _
          _ ≤ ℵ₀ + ℵ₀ := add_le_add hz1 hM.le
          _ = ℵ₀ := Cardinal.add_eq_self le_rfl
      · rw [← hM]
        exact Cardinal.mk_le_mk_of_subset Set.subset_union_right
    · intro E hE _
      let E' : Set L := Subtype.val '' E
      have heq : #E' = #E := Cardinal.mk_image_eq Subtype.val_injective
      have hrow : ∀ i : I, z i ⊆ E → captureConst E' (emb i).val := by
        intro i hi
        apply hcert (emb i) E'
        intro x hx
        let xD : D := ⟨x,hZD _ hx⟩
        exact ⟨xD,hi (Or.inl hx),rfl⟩
      let q : {i : I | z i ⊆ E} → {a : L | captureConst E' a} :=
        fun i => ⟨(emb i).val,hrow i i.property⟩
      have hq : Function.Injective q := by
        intro a b hab
        have he : (emb a).val = (emb b).val := congrArg (fun x => x.val) hab
        exact Subtype.ext (emb.injective (Subtype.ext he))
      exact (Cardinal.mk_le_of_injective hq).trans (by
        rw [← heq]; exact hupper E' (heq ▸ hE))
  exact indexS_of_types (Cardinal.mk_out _) hD hz

/-- Forward support return at any one stage. 'included', 'cover', 'small' and
'captureConst' are the literal interpretation of internal inclusion, inclusion
in a diagonal copy, internal cardinal bound and capture by a diagonal test.
The support theorem and internal finite-certificate transfer are explicit premises. -/
theorem indexS_of_stage_support {L : Type u} {Param : Type v}
    (small : Cardinal.{u} → Param → Prop) (cover : Param → Set L → Prop)
    (included : Param → Param → Prop)
    (capture : Param → L → Prop) (captureConst : Set L → L → Prop)
    (standardReturn : ∀ θ, ℵ₀ ≤ θ → ∀ T, small θ T →
      ∃ D : Set L, #D ≤ θ ∧ cover T D)
    (cover_mono : ∀ T {D E : Set L}, D ⊆ E → cover T D → cover T E)
    (cover_subset : ∀ {T F}, included F T → ∀ D, cover T D → cover F D)
    (cover_inter : ∀ F D E, cover F D → cover F E → cover F (D ∩ E))
    (finiteCert : ∀ T a, capture T a → ∃ F : Param,
      small ℵ₀ F ∧ included F T ∧ ∀ E, cover F E → captureConst E a)
    {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hL : μ ≤ #L) (T : Param)
    (hT : small μ T) (hlarge : Order.succ μ ≤ #{a : L | capture T a})
    (hupper : ∀ D : Set L, ℵ₀ ≤ #D →
      #{a : L | captureConst D a} ≤ spectrumF (#D)) :
    IndexS μ := by
  classical
  obtain ⟨D0,hD0,hcover0⟩ := standardReturn μ hμ.le T hT
  obtain ⟨D,hD0D,hD⟩ := enlarge_card hμ.le hD0 hL
  have hcover := cover_mono T hD0D hcover0
  let C : Set L := {a | capture T a}
  have h : ∀ a : C, ∃ Z : Set L, #Z ≤ ℵ₀ ∧ Z ⊆ D ∧
      ∀ E, Z ⊆ E → captureConst E a := by
    intro a
    obtain ⟨F,hF,hinc,hcert⟩ := finiteCert T a a.property
    obtain ⟨Z,hZ,hZcover⟩ := standardReturn ℵ₀ le_rfl F hF
    let W := Z ∩ D
    have hW : cover F W := cover_inter F Z D hZcover (cover_subset hinc D hcover)
    refine ⟨W,(Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans hZ,
      Set.inter_subset_right, ?_⟩
    intro E hWE
    exact hcert E (cover_mono F hWE hW)
  choose Z hZ hZD hcert using h
  exact indexS_of_standard_certificates hμ D C hD hlarge Z hZ hZD captureConst hcert hupper

/-- Infinite-index transfer needs only the two standard membership facts:
the infinite index is in the diagonal copy of the full natural-number set and
not in any finite standard subset. -/
theorem infHits_of_standard_membership {L : Type u} (π : L → ℕ → L)
    (memStd : Set ℕ → Prop) (hfinite : ∀ S : Set ℕ, S.Finite → ¬ memStd S)
    {a : L} {D : Set L} (h : memStd {n | π a n ∈ D}) :
    InfHits π a D := by
  intro k
  by_contra hn
  apply hfinite {n | π a n ∈ D} _ h
  apply (Set.finite_lt_nat k).subset
  intro n hmem
  exact lt_of_not_ge (fun hkn => hn ⟨n,hkn,hmem⟩)

/-- Full standard backward profile return using a diagonal-copy support theorem.
This statement works at every ordinal stage where the explicit transfer and
support properties have been established, independent of external well-foundedness
of the model's natural-number sort. -/
theorem stage_profile_max {L : Type u} {Param : Type v}
    (small : Cardinal.{u} → Param → Prop) (cover : Param → Set L → Prop)
    (capture : Param → L → Prop) (constant : Set L → Param)
    (π : L → ℕ → L) (memStd : Set ℕ → Prop)
    (standardReturn : ∀ θ, ℵ₀ ≤ θ → ∀ T, small θ T →
      ∃ D : Set L, #D ≤ θ ∧ cover T D)
    (cover_mono : ∀ T {D E : Set L}, D ⊆ E → cover T D → cover T E)
    (capture_mono : ∀ T D a, cover T D → capture T a → capture (constant D) a)
    (constant_small : ∀ (D : Set L) θ, #D ≤ θ → small θ (constant D))
    (transfer : ∀ D a, capture (constant D) a ↔ memStd {n | π a n ∈ D})
    (hfinite : ∀ S : Set ℕ, S.Finite → ¬ memStd S)
    (hwhole : memStd Set.univ)
    {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hL : θ ≤ #L)
    (hQ : ∀ D : Set L, ℵ₀ ≤ #D → #{a : L | InfHits π a D} ≤ spectrumF (#D))
    (hP : ∃ D : Set L, #D = θ ∧ spectrumF θ ≤ #{a : L | AlwaysHits π a D}) :
    (∀ T, small θ T → #{a : L | capture T a} ≤ spectrumF θ) ∧
    ∃ D : Set L, #D = θ ∧ small θ (constant D) ∧
      #{a : L | capture (constant D) a} = spectrumF θ := by
  classical
  have hup : ∀ T, small θ T → #{a : L | capture T a} ≤ spectrumF θ := by
    intro T hT
    obtain ⟨D0,hD0,hcov0⟩ := standardReturn θ hθ T hT
    obtain ⟨D,hD0D,hD⟩ := enlarge_card hθ hD0 hL
    have hcov := cover_mono T hD0D hcov0
    have hsub : {a : L | capture T a} ⊆ {a : L | InfHits π a D} := by
      intro a ha
      exact infHits_of_standard_membership π memStd hfinite
        ((transfer D a).mp (capture_mono T D a hcov ha))
    exact (Cardinal.mk_le_mk_of_subset hsub).trans (hD ▸ hQ D (hD.symm ▸ hθ))
  obtain ⟨D,hD,hPlow⟩ := hP
  have hsmall := constant_small D θ hD.le
  refine ⟨hup,D,hD,hsmall,le_antisymm (hup _ hsmall) ?_⟩
  apply hPlow.trans
  apply Cardinal.mk_le_mk_of_subset
  intro a ha
  apply (transfer D a).mpr
  have hEq : {n | π a n ∈ D} = Set.univ := by
    ext n
    exact ⟨fun _ => Set.mem_univ _,fun _ => ha n⟩
  rw [hEq]
  exact hwhole

/-- Downward cover reduction used by the ccc absoluteness argument:
a coordinatewise superset of countably infinite supports retains the bounds. -/
theorem sparseSupport_of_supersets {I L : Type u} {z w : I → Set L}
    (hz : SparseSupport z) (hw : ∀ i, #(w i) = ℵ₀)
    (hsub : ∀ i, z i ⊆ w i) : SparseSupport w := by
  refine ⟨hw, ?_⟩
  intro D hD hsmall
  exact (Cardinal.mk_le_mk_of_subset
    (fun i hi => (hsub i).trans hi)).trans (hz.2 D hD hsmall)

/-- Upward cover reduction: bounds on a collection of ground pools extend to
all pools having a same-cardinality ground superset. The cover relation is
the precise set-theoretic input supplied by ccc name localization. -/
theorem sparseSupport_of_pool_cover {I L : Type u} {z : I → Set L}
    (hz : ∀ i, #(z i) = ℵ₀) (Ground : Set (Set L))
    (hbound : ∀ D ∈ Ground, ℵ₀ ≤ #D → #D < #L →
      #{i : I | z i ⊆ D} ≤ spectrumF (#D))
    (hcover : ∀ D : Set L, ℵ₀ ≤ #D → #D < #L →
      ∃ E ∈ Ground, D ⊆ E ∧ #D = #E) : SparseSupport z := by
  refine ⟨hz, ?_⟩
  intro D hD hsmall
  obtain ⟨E,hEG,hDE,hcard⟩ := hcover D hD hsmall
  have h := hbound E hEG (hcard ▸ hD) (hcard ▸ hsmall)
  have hsub : {i : I | z i ⊆ D} ⊆ {i : I | z i ⊆ E} := fun i hi => hi.trans hDE
  exact (Cardinal.mk_le_mk_of_subset hsub).trans (hcard.symm ▸ h)

/-- Reverse of the classical ZFC criterion using only the asserted maxima for
P and the constant-pool P upper bound; there is no need for eventual difference. -/
theorem indexS_of_P_profile {L : Type u} (π : L → ℕ → L)
    {μ : Cardinal.{u}} (hμ : ℵ₀ < μ)
    (D : Set L) (hD : #D = μ)
    (hlarge : Order.succ μ ≤ #{a : L | AlwaysHits π a D})
    (hupper : ∀ E : Set L, ℵ₀ ≤ #E →
      #{a : L | AlwaysHits π a E} ≤ spectrumF (#E)) :
    IndexS μ := by
  let C : Set L := {a : L | AlwaysHits π a D}
  let Z : C → Set L := fun a => Set.range (π a)
  have hZ : ∀ a, #(Z a) ≤ ℵ₀ := by
    intro a
    let : Countable (Z a) := (Set.countable_range (π a)).to_subtype
    exact Cardinal.mk_le_aleph0
  have hZD : ∀ a, Z a ⊆ D := by
    intro a
    exact Set.range_subset_iff.mpr a.property
  have hcert : ∀ a : C, ∀ E : Set L, Z a ⊆ E → AlwaysHits π a E :=
    fun a E h => Set.range_subset_iff.mp h
  exact indexS_of_standard_certificates hμ D C hD hlarge Z hZ hZD
    (fun E a => AlwaysHits π a E) hcert hupper

end PullbackSpectrumMAD

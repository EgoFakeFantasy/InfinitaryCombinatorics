import InfinitaryCombinatorics.PCF.SpectralLabelCover
import InfinitaryCombinatorics.PCF.SpectralPrefixBound

/-!
# Exempting designated upper labels from all the tests

A common charge of μ high labels is available if the bounded prefixes
have spectrum strictly below μ. It can be added to the separate list
of lower labels, with no countability condition on the cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ ν τ : Cardinal.{u}}

/-- Light rows on the lower spectrum from the strict earlier cohorts. -/
theorem low_cohort_book (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (lists : ∀ χ < μ, FactorLimit a χ → ∃ l : Point χ → Cardinal.{u},
      ∀ ν, FirstTrace a χ ν → ν ∈ range l) :
    LightBook a {ν | Possible a ν ∧ ν ≤ μ} := by
  classical
  obtain ⟨f,hf⟩ := factor_limit_book a
  let F (o : Option (Option I)) := Option.elim o (range a)
    (fun j => {ν | FactorLimit a (f j) ∧ FirstTrace a (f j) ν ∧ f j < μ})
  have hx (i : I) : #(Option (Option I)) < a i := by
    rw [mk_option,mk_option]
    exact add_lt_of_lt (hr i).aleph0_le
      (add_lt_of_lt (hr i).aleph0_le (hp i) (one_lt_aleph0.trans_le (hr i).aleph0_le))
      (one_lt_aleph0.trans_le (hr i).aleph0_le)
  apply LightBook.of_cover (F := F) hr hx
  · rintro ν ⟨h,le⟩
    by_cases p : ν ∈ range a
    · exact mem_iUnion.mpr ⟨none,p⟩
    obtain ⟨χ,hχ,birth⟩ := Possible.first_trace h hr hp p
    obtain ⟨j,rfl⟩ := hf χ hχ
    exact mem_iUnion.mpr ⟨some j,hχ,birth,birth.1.trans_le le⟩
  rintro (_ | j)
  · choose G hg using fun i => progressive_generator hr hp (possible_coordinate a hr i)
    exact ⟨I,a,G,Subset.rfl,hg,fun i => (mk_subtype_le (fun x => i ∈ G x)).trans_lt (hp i)⟩
  by_cases h : f j < μ
  · obtain ⟨X,b,G,hit,hg,light⟩ := FirstTrace.book hr hp (lists (f j) h)
    exact ⟨X,b,G,fun _ hv => hit ⟨hv.1,hv.2.1⟩,hg,light⟩
  choose G hg using fun i => progressive_generator hr hp (possible_coordinate a hr i)
  exact ⟨I,a,G,fun _ hv => (h hv.2.2).elim,hg,
    fun i => (mk_subtype_le (fun x => i ∈ G x)).trans_lt (hp i)⟩

/-- The paid label set may be selected after inspecting the tests. -/
theorem LightBook.add_upper_rows (old : LightBook a {ν | Possible a ν ∧ ν ≤ μ})
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hpre : ∀ χ < μ, (belowIdeal a μ).Small (· ∈ {i | a i ≤ χ}))
    (P : Set Cardinal.{u}) (pay : #P ≤ lift.{u+1} μ) :
    LightBook a {ν | Possible a ν ∧ (ν ≤ μ ∨ ν ∈ P)} := by
  classical
  obtain ⟨e⟩ : Nonempty (P ↪ Point μ) := by
    rw [← lift_mk_le',show #(Point μ) = μ from mk_ord_toType _,lift_id'.{u,u+1}]
    exact pay
  let Y := {x : P | Possible a x.val ∧ μ < x.val}
  let X := (e '' Y)
  choose t ht he using fun x : X => x.property
  let b (x : X) := (t x).val
  have high (x : X) : μ < b x := (ht x).2
  have poss (x : X) : Possible a (b x) := (ht x).1
  have tail (x : X) (χ) (h : χ < μ) : ¬ OnSupport a {i | a i ≤ χ} (b x) :=
    fun h' => (high x).not_ge ((below_iff_onSupport hr).mp (hpre _ h) _ h').le
  obtain ⟨G,hG,light⟩ := sparse_cofinal_rows hr hp
    ((mk_set_le X).trans (mk_ord_toType _).le) high poss tail
  obtain ⟨D,d,T,hit,gen,inc⟩ := old
  let c := Sum.elim d b
  let A := Sum.elim T G
  refine ⟨D ⊕ X,c,A,?_,Sum.rec gen hG,fun i => ?_⟩
  · rintro ν ⟨hv,h⟩
    rcases le_or_gt ν μ with l|l
    · obtain ⟨j,hj⟩ := hit ⟨hv,l⟩
      exact ⟨Sum.inl j,hj⟩
    let z : P := ⟨ν,h.resolve_left l.not_ge⟩
    let x : X := ⟨e z,mem_image_of_mem e (show z ∈ Y from ⟨hv,l⟩)⟩
    exact ⟨Sum.inr x,congrArg Subtype.val (e.injective (he x))⟩
  have sub : {x | i ∈ A x} ⊆
      Sum.inl '' {j | i ∈ T j} ∪ Sum.inr '' {j | i ∈ G j} := by
    rintro (j|j) hj
    · exact Or.inl ⟨j,hj,rfl⟩
    exact Or.inr ⟨j,hj,rfl⟩
  exact (mk_le_mk_of_subset sub).trans_lt ((mk_union_le _ _).trans_lt
    (add_lt_of_lt (hr i).aleph0_le (mk_image_le.trans_lt (inc i))
      (mk_image_le.trans_lt (light i))))

end InfinitaryCombinatorics.PCF

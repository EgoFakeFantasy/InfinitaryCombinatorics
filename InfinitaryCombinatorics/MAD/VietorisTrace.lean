import InfinitaryCombinatorics.MAD.PsiBlocks

/-!
# Trace and single-ultrafilter criteria

Guzmán–Hrušák–Rodrigues–Todorčević–Tomita, arXiv:2004.08760v1, §2.
Upper open neighbourhoods require **almost** inclusion at every added
point; see also the example in `VietorisDiagonal`.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Topology Filter
variable {A : Set (Set ℕ)} {C : FinSequence ℕ} {p : Ultrafilter ℕ}

/-- Indices of the blocks contained in a reservoir. -/
def inside (C : FinSequence ℕ) (P : Set ℕ) : Set ℕ := {n | C.block n ⊆ P}

/-- A nonempty set of added points is a point of the hyperspace.
It need not be a compact subset of Ψ. -/
def branches (L : Set A) (hL : L.Nonempty) : Exp (PsiSpace A) :=
  ⟨point '' L,hL.image _,isClosed_image_point L⟩

theorem blocks_avoid (C : FinSequence ℕ) {F : Set ℕ} (hf : F.Finite) :
    ∀ᶠ n in atTop, Disjoint (C.block n) F := by
  have h : ∀ᶠ n in atTop, ∀ i ∈ F, i ∉ C.block n := by
    refine hf.eventually_all.mpr fun i _ => ?_
    by_cases hi : ∃ m, i ∈ C.block m
    · obtain ⟨m,hm⟩ := hi
      filter_upwards [eventually_gt_atTop m] with n hn
      exact disjoint_left.mp (C.disjoint _ _ hn.ne) hm
    · exact Eventually.of_forall (not_exists.mp hi)
  exact h.mono fun _ hh => disjoint_left.2 fun _ hi hj => hh _ hj hi

/-- Lemma 2.2(1). -/
theorem cluster_branches {K : Exp (PsiSpace A)}
    (h : MapClusterPt K atTop (blocks A C)) :
    ∃ (L : Set A) (hL : L.Nonempty), K = branches L hL := by
  have absent (n : ℕ) (hn : nat n ∈ K.points) : False := by
    have hhit : ∃ᶠ m in atTop, ((blocks A C m).points ∩ {nat n}).Nonempty :=
      mapClusterPt_iff_frequently.mp h _
        ((Exp.isOpen_hit (isOpen_singleton_nat n)).mem_nhds ⟨nat n,hn,rfl⟩)
    obtain ⟨m,⟨_,⟨i,hi,rfl⟩,he⟩,hd⟩ :=
      (hhit.and_eventually (blocks_avoid C (finite_singleton n))).exists
    exact disjoint_left.mp hd hi (nat.inj (mem_singleton_iff.mp he))
  let L := point ⁻¹' K.points
  have he : K.points = point '' L := by
    refine Subset.antisymm ?_ (image_preimage_subset _ _)
    rintro (n|a) hx
    · exact (absent n hx).elim
    · exact ⟨a,hx,rfl⟩
  obtain ⟨x,hx⟩ := K.nonempty
  obtain ⟨a,ha,_⟩ := (he ▸ hx : x ∈ point '' L)
  exact ⟨L,⟨a,ha⟩,Exp.ext he⟩

private theorem hit_of_trace {a : A} {U : Set (PsiSpace A)} (hu : IsOpen U)
    (ha : point a ∈ U) :
    ∀ᶠ n in atTop, n ∈ R0.trace C a.val → ((blocks A C n).points ∩ U).Nonempty := by
  filter_upwards [blocks_avoid C (hu a ha)] with n hn
  rintro ⟨i,hi,hb⟩
  exact ⟨nat i,mem_image_of_mem _ hb,not_not.mp fun he => disjoint_left.mp hn hb ⟨hi,he⟩⟩

/-- A fixed free ultrafilter must satisfy every upper and every lower test. -/
theorem blocks_tendsto_iff (hp : (p : Filter ℕ) ≤ atTop)
    {L : Set A} (hL : L.Nonempty) :
    Tendsto (blocks A C) (p : Filter ℕ) (𝓝 (branches L hL)) ↔
      (∀ P : Set ℕ, (∀ a ∈ L, (a.val \ P).Finite) → inside C P ∈ p) ∧
      (∀ a ∈ L, R0.trace C a.val ∈ p) := by
  rw [Exp.tendsto_iff]
  constructor
  · rintro ⟨upper,hit⟩
    constructor
    · intro P hP
      let U : Set (PsiSpace A) := point '' L ∪ nat '' P
      have hu : IsOpen U := by
        intro a ha
        rcases ha with ⟨b,hb,he⟩|⟨n,_,he⟩
        · cases point.inj he
          exact (hP a hb).subset fun i h => ⟨h.1,fun hi => h.2 (.inr (mem_image_of_mem _ hi))⟩
        · cases he
      change ∀ᶠ n in (p : Filter ℕ), C.block n ⊆ P
      filter_upwards [upper _ hu subset_union_left] with n hn i hi
      rcases hn (mem_image_of_mem _ hi) with ⟨b,_,he⟩|⟨j,hj,he⟩
      · cases he
      · exact nat.inj he ▸ hj
    · intro a ha
      change ∀ᶠ n in (p : Filter ℕ), n ∈ R0.trace C a.val
      filter_upwards [hit _ (isOpen_basic a ∅)
        ⟨point a,mem_image_of_mem _ ha,mem_basic _ _⟩] with n hn
      obtain ⟨_,⟨i,hi,rfl⟩,h⟩ := hn
      exact ⟨i,(inl_mem_basic_iff.mp h).1,hi⟩
  · rintro ⟨upper,hit⟩
    constructor
    · intro U ho hs
      have H := upper (nat ⁻¹' U) fun a ha => ho _ (hs (mem_image_of_mem _ ha))
      filter_upwards [show inside C (nat ⁻¹' U) ∈ (p : Filter ℕ) from H] with n hn
      exact image_subset_iff.mpr hn
    · rintro U ho ⟨_,⟨a,ha,rfl⟩,hu⟩
      filter_upwards [show R0.trace C a.val ∈ (p : Filter ℕ) from hit a ha,
        (hit_of_trace (C := C) ho hu).filter_mono hp] with n hn hh
      exact hh hn

/-- The centred family in the Vietoris trace criterion. -/
def tests (C : FinSequence ℕ) (L : Set A) (P : Set ℕ) : Set (Set ℕ) :=
  insert (inside C P) ((fun a : A => R0.trace C a.val) '' L)

theorem centered_of_eventually {F : Filter ℕ} [F.NeBot] (hf : F ≤ atTop)
    {T : Set (Set ℕ)} (h : ∀ t ∈ T, t ∈ F) : R0.Centered T := by
  intro E he he' _
  have H : ∀ᶠ n in F, ∀ t ∈ E, n ∈ t := he'.eventually_all.2 fun t ht => h t (he ht)
  exact Nat.frequently_atTop_iff_infinite.mp
    ((H.mono fun _ hh => mem_iInter₂.mpr hh).frequently.filter_mono hf)

/-- Lemma 2.2(2) with the upper tests actually obtained from open sets:
one may absent finitely many points separately on each member of `L`. -/
theorem cluster_branches_iff {L : Set A} (hL : L.Nonempty) :
    MapClusterPt (branches L hL) atTop (blocks A C) ↔
      ∀ P : Set ℕ, (∀ a ∈ L, (a.val \ P).Finite) → R0.Centered (tests C L P) := by
  constructor
  · intro h P hP
    obtain ⟨p,hp,hl⟩ := cluster_iff_ultrafilter.mp h
    obtain ⟨upper,hit⟩ := (blocks_tendsto_iff hp hL).mp hl
    apply centered_of_eventually hp
    rintro t (rfl|⟨a,ha,rfl⟩)
    · exact upper P hP
    · exact hit _ ha
  · intro h
    refine mapClusterPt_iff_frequently.2 fun V hv => ?_
    obtain ⟨u,hf,ho,hs,hi,hsub⟩ := Exp.neighbourhood hv
    let P := nat ⁻¹' (⋃₀ u : Set (PsiSpace A))
    have hP (a) (ha : a ∈ L) : (a.val \ P).Finite :=
      isOpen_sUnion ho a (hs (mem_image_of_mem _ ha))
    have witnesses : ∀ U ∈ u, ∃ a ∈ L, point a ∈ U := by
      intro U hU
      obtain ⟨_,⟨a,ha,rfl⟩,hh⟩ := hi U hU
      exact ⟨a,ha,hh⟩
    letI : Nonempty A := ⟨hL.choose⟩
    choose! a ha hh using witnesses
    let t := fun U => R0.trace C (a U).val
    let E := insert (inside C P) (t '' u)
    have he : E ⊆ tests C L P := by
      rintro _ (rfl|⟨U,hU,rfl⟩)
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨_,ha U hU,rfl⟩
    have meets : ∃ᶠ n in atTop, n ∈ ⋂ B ∈ E, B :=
      Nat.frequently_atTop_iff_infinite.mpr (h P hP E he ((hf.image t).insert _) (insert_nonempty _ _))
    have hits : ∀ᶠ n in atTop, ∀ U ∈ u, n ∈ t U → ((blocks A C n).points ∩ U).Nonempty :=
      hf.eventually_all.2 fun U hU => hit_of_trace (ho U hU) (hh U hU)
    apply (meets.and_eventually hits).mono
    rintro n ⟨hn,hh'⟩
    have hm := mem_iInter₂.mp hn
    exact hsub _ (image_subset_iff.mpr (hm _ (mem_insert _ _)))
      fun U hU => hh' U hU (hm _ (mem_insert_of_mem _ (mem_image_of_mem _ hU)))

/-- One ultrafilter must work simultaneously for **all** selectors. -/
def Captures (A : Set (Set ℕ)) (C : FinSequence ℕ) (p : Ultrafilter ℕ) : Prop :=
  ∀ f : ℕ → ℕ, (∀ n, f n ∈ C.block n) → ∃ a ∈ A, {n | f n ∈ a} ∈ p

/-- Lemma 2.3: the limit consists of exactly those branches whose trace is large. -/
theorem tendsto_of_captures (hp : (p : Filter ℕ) ≤ atTop) (h : Captures A C p) :
    ∃ K, Tendsto (blocks A C) (p : Filter ℕ) (𝓝 K) := by
  let L := {a : A | R0.trace C a.val ∈ p}
  have all (f : ℕ → ℕ) (hf : ∀ n, f n ∈ C.block n) :
      ∃ a ∈ L, ∀ᶠ n in (p : Filter ℕ), f n ∈ a.val := by
    obtain ⟨a,ha,hh⟩ := h f hf
    refine ⟨⟨a,ha⟩, ?_,hh⟩
    exact mem_of_superset (f := (p : Filter ℕ)) hh fun n hn => ⟨f n,hn,hf n⟩
  choose g hg using C.nonempty
  obtain ⟨a,ha,_⟩ := all g hg
  have hL : L.Nonempty := ⟨a,ha⟩
  refine ⟨branches L hL,(blocks_tendsto_iff hp hL).2 ⟨?_,fun _ h' => h'⟩⟩
  intro P hP
  by_contra hbad
  have he : ∀ᶠ n in (p : Filter ℕ), ¬ C.block n ⊆ P := Ultrafilter.compl_mem_iff_notMem.2 hbad
  have sel (n) : ∃ i ∈ C.block n, ¬ C.block n ⊆ P → i ∉ P := by
    by_cases hn : C.block n ⊆ P
    · exact ⟨g n,hg n,fun h' => (h' hn).elim⟩
    · obtain ⟨i,hi,he'⟩ := not_subset.mp hn
      exact ⟨i,hi,fun _ => he'⟩
  choose f hf hne using sel
  obtain ⟨b,hb,hf'⟩ := all f hf
  obtain ⟨n,hn,hm,hd⟩ := (he.and (hf'.and ((blocks_avoid C (hP b hb)).filter_mono hp))).exists
  exact disjoint_left.mp hd (hf n) ⟨hm,hne n hn⟩

end InfinitaryCombinatorics.TBE.PsiSpace

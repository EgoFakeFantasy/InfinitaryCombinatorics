import InfinitaryCombinatorics.MAD.EDAnalytic
import InfinitaryCombinatorics.MAD.Tight

/-!
# Strongly MAD families of functions under 𝔟 = 𝔠

Raghavan, *Maximal almost disjoint families of functions*, Definitions 1–2,
Lemma 14 and Theorem 15. Graphs live in ω × ω; no vertical lines are
allowed in a finite cover. The local diagonalization only needs fewer than
𝔟 old functions. We use simultaneous escape on the coded plane and then
thin the witness to the graph of a total function.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants

variable {F : Set (ℕ → ℕ)} {f g : ℕ → ℕ}

theorem AvoidsGraphs.mono {G : Set (ℕ → ℕ)} {X : Set (ℕ × ℕ)}
    (h : AvoidsGraphs G X) (sub : F ⊆ G) : AvoidsGraphs F X := by
  rintro ⟨s,hs,ss,small⟩
  exact h ⟨s,hs,ss.trans (image_mono sub),small⟩

theorem ed_iff_graph_inter : ED f g ↔ (graph f ∩ graph g).Finite := by
  constructor
  · intro h
    apply (h.image fun n => (n, f n)).subset
    rintro ⟨n,k⟩ ⟨(e : k = f n),(d : k = g n)⟩
    exact ⟨n,e.symm.trans d,Prod.ext rfl e.symm⟩
  intro h
  apply (h.image Prod.fst).subset
  exact fun n h => ⟨(n,f n),⟨rfl,h⟩,rfl⟩

theorem avoidsGraphs_of_ed (h : ∀ g ∈ F, ED f g) :
    AvoidsGraphs F (graph f) := by
  have ho : graph f ∈ Orthogonal (graph '' F) := by
    rintro _ ⟨g,hg,rfl⟩
    exact ed_iff_graph_inter.mp (h _ hg)
  intro small
  have hh : (graph f ∩ graph f).Finite := orthogonal_generated_iff.mpr ho _ small
  exact (ed_iff_graph_inter.mpr hh).ne rfl

/-- The countable-family condition in Definition 2 already implies
maximality: test a repeated function eventually different from the family. -/
theorem stronglyMADED_of_hits (ha : F.Pairwise ED)
    (hit : ∀ u : ℕ → ℕ → ℕ, (∀ i, AvoidsGraphs F (graph (u i))) →
      ∃ g ∈ F, ∀ i, {n | u i n = g n}.Infinite) : StronglyMADED F := by
  refine ⟨⟨ha,fun f => ?_⟩,hit⟩
  by_contra! h
  obtain ⟨g,hg,agree⟩ := hit (fun _ => f) (fun _ => avoidsGraphs_of_ed h)
  exact agree 0 (h g hg)

theorem ed_extension_of_lt_b (hb : #F < boundingNumber) :
    ∃ f : ℕ → ℕ, ∀ g ∈ F, ED f g := by
  have h : ∃ b, ∀ g ∈ F, EventuallyLE g b := by
    by_contra hn
    exact hb.not_ge (csInf_le' ⟨F,hn,rfl⟩)
  obtain ⟨b,hb⟩ := h
  refine ⟨fun n => b n + 1,fun g hg => ?_⟩
  obtain ⟨N,hN⟩ := hb g hg
  apply (finite_lt_nat N).subset
  intro n hn
  change b n + 1 = g n at hn
  exact lt_of_not_ge fun ge => (Nat.not_succ_le_self _) (hn.trans_le (hN _ ge))

/-- Transport the simultaneous positive-set escape lemma along a coding
of a countable domain. The finite error in each cover is transported too. -/
theorem simultaneous_escape_equiv {X : Type} (e : X ≃ ℕ) {A : Set (Set X)}
    (ha : ADFamily A) (hb : #A < boundingNumber)
    (s : ℕ → Set X) (hs : ∀ n, ¬ InIdeal A (s n)) :
    ∃ b ∈ Orthogonal A, ∀ n, (b ∩ s n).Infinite := by
  have hp : ADFamily (Set.image e '' A) := by
    constructor
    · rintro _ ⟨a,h,rfl⟩
      exact (ha.1 _ h).image e.injective.injOn
    rintro _ ⟨a,h,rfl⟩ _ ⟨b,k,rfl⟩ ne
    rw [← image_inter e.injective]
    exact (ha.2 a h b k (fun h => ne (h ▸ rfl))).image _
  have small (n) : ¬ InIdeal (Set.image e '' A) (e '' s n) := by
    intro h
    apply hs n
    simpa [image_image] using inIdeal_push e.symm h
  obtain ⟨u,_,ho,hi⟩ := simultaneous_escape hp (mk_image_le.trans_lt hb)
    (fun i => e '' s i) small
  refine ⟨e ⁻¹' u,fun a h => ?_,fun i h => hi i ?_⟩
  · apply ((ho _ (mem_image_of_mem _ h)).preimage e.injective.injOn).subset
    intro x hx
    exact ⟨hx.1,mem_image_of_mem _ hx.2⟩
  apply (h.image e).subset
  rintro _ ⟨⟨x,hx,rfl⟩,hm⟩
  exact ⟨x,⟨hm,hx⟩,rfl⟩

/-- Raghavan's Lemma 14, with the local hypothesis stated directly.
The same new total function works for the entire sequence of tests. -/
theorem ed_simultaneous_extension (ha : F.Pairwise ED) (hb : #F < boundingNumber)
    (u : ℕ → ℕ → ℕ) (hu : ∀ i, AvoidsGraphs F (graph (u i))) :
    ∃ f, (∀ g ∈ F, ED f g) ∧ ∀ i, {n | u i n = f n}.Infinite := by
  obtain ⟨X,hX,hits⟩ := simultaneous_escape_equiv Nat.pairEquiv (graph_ad ha)
    (mk_image_le.trans_lt hb) (fun i => graph (u i)) hu
  obtain ⟨g,hg⟩ := ed_extension_of_lt_b hb
  let v : ℕ → ℕ → ℕ
    | 0 => g
    | i+1 => u i
  have act (i) : ((X ∪ graph g) ∩ graph (v i)).Infinite := by
    cases i with
    | zero =>
      have inf : (graph g).Infinite := by
        intro hf
        exact ((ed_iff_graph_inter (f := g) (g := g)).mpr (hf.subset inter_subset_left)).ne rfl
      exact inf.mono (fun _ h => ⟨Or.inr h,h⟩)
    | succ i => exact (hits i).mono (fun _ h => ⟨Or.inl h.1,h.2⟩)
  obtain ⟨f,sub,hf⟩ := splice_active_graphs v act
  refine ⟨f,fun k hk => ed_iff_graph_inter.mpr ?_,fun i h => hf (i+1) ?_⟩
  · apply ((hX _ (mem_image_of_mem _ hk)).union (ed_iff_graph_inter.mp (hg _ hk))).subset
    intro z hz
    rcases sub hz.1 with (a | a) | a
    · exact Or.inl ⟨a,hz.2⟩
    · exact Or.inr ⟨a,hz.2⟩
    exact Or.inr ⟨a,hz.2⟩
  exact ed_iff_graph_inter.mp (show ED (u i) f from h).symm

/-- Closure under finite tests: each finite part can be covered by
some family satisfying the invariant. This allows intermediate stages
to preserve additional avoidance requirements as well as ED. -/
def EDClosed (P : Set (ℕ → ℕ) → Prop) :=
  ∀ A, (∀ H ⊆ A, H.Finite → ∃ B, H ⊆ B ∧ P B) → P A

theorem pairwiseED_closed : EDClosed (fun A => A.Pairwise ED) := by
  intro A h f hf g hg ne
  obtain ⟨B,sub,ok⟩ := h {f,g} (insert_subset hf (singleton_subset_iff.mpr hg))
    ((finite_singleton _).insert _)
  exact ok (sub (by simp)) (sub (by simp)) ne

theorem EDClosed.past {P : Set (ℕ → ℕ) → Prop} (hp : EDClosed P)
    (f : CIndex → ℕ → ℕ) (hF : P F) (S : Set CIndex)
    (h : ∀ i ∈ S, P (insert (f i) (F ∪ f '' Iio i))) :
    P (F ∪ f '' S) := by
  refine hp _ (fun H sub fin => ?_)
  have e : ∃ t ⊆ f '' S, t.Finite ∧ H \ F = t :=
    ⟨_,fun _ hx => (sub hx.1).resolve_left hx.2,fin.diff,rfl⟩
  obtain ⟨t,ts,tf,he⟩ := exists_subset_image_finite_and.mp e
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp only [image_empty] at he
    exact ⟨F,diff_eq_empty.mp he,hF⟩
  obtain ⟨i,hi,top⟩ := Set.exists_max_image t id tf ht
  refine ⟨_,?_,h i (ts hi)⟩
  intro x hx
  by_cases hxf : x ∈ F
  · exact Or.inr (Or.inl hxf)
  obtain ⟨j,hj,rfl⟩ := show x ∈ f '' t from he ▸ (show x ∈ H \ F from ⟨hx,hxf⟩)
  rcases lt_or_eq_of_le (show j ≤ i from top _ hj) with lt | rfl
  · exact Or.inr (Or.inr ⟨_,lt,rfl⟩)
  exact mem_insert _ _

/-- One fresh total function per requirement. No regularity of the
continuum is needed: only a fixed small seed and one initial segment
are combined at any step. -/
theorem ed_schedule {T : Type} [Nonempty T] (ht : #T ≤ 𝔠)
    {P : Set (ℕ → ℕ) → Prop} (hp : EDClosed P)
    (hF : P F) (hc : #F < 𝔠) (Q : T → Set (ℕ → ℕ) → Prop)
    (step : ∀ t B, P B → #B < 𝔠 → ∃ f, f ∉ B ∧ P (insert f B) ∧
      ∀ D, insert f B ⊆ D → Q t D) :
    ∃ D, F ⊆ D ∧ #D = 𝔠 ∧ P D ∧ ∀ t, Q t D := by
  classical
  obtain ⟨q,hq⟩ := continuum_schedule T ht
  have pick (i : CIndex) (B : Set (ℕ → ℕ)) :
      ∃ f, P B → #B < 𝔠 → f ∉ B ∧ P (insert f B) ∧
        ∀ D, insert f B ⊆ D → Q (q i) D := by
    by_cases h : P B ∧ #B < 𝔠
    · obtain ⟨f,hf⟩ := step (q i) B h.1 h.2
      exact ⟨f,fun _ _ => hf⟩
    exact ⟨fun _ => 0,fun hb hbc => (h ⟨hb,hbc⟩).elim⟩
  let f : CIndex → ℕ → ℕ := wellFounded_lt.fix fun i v =>
    (pick i (F ∪ range (fun j : Iio i => v j.val j.property))).choose
  let B (i : CIndex) := F ∪ f '' Iio i
  let D := F ∪ f '' Set.univ
  let R (i) := f i ∉ B i ∧ P (insert (f i) (B i)) ∧ Q (q i) D
  have ok (i) : R i := by
    refine wellFounded_lt.induction (C := R) i ?_
    intro i ih
    have eq : f i = (pick i (B i)).choose := by
      have e : f i = (pick i (F ∪ range (fun j : Iio i => f j.val))).choose :=
        WellFounded.fix_eq _ _ _
      rw [show range (fun j : Iio i => f j.val) = f '' Iio i by
        ext x
        exact ⟨fun ⟨j,h⟩ => ⟨_,j.property,h⟩,fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩] at e
      exact e
    have hi : #(Iio i) < 𝔠 := lt_ord.mp (Ordinal.typein_lt_self i)
    have sm : #(B i) < 𝔠 := (mk_union_le _ _).trans_lt
      (add_lt_of_lt aleph0_lt_continuum.le hc (mk_image_le.trans_lt hi))
    have hb := (pick i (B i)).choose_spec
      (hp.past f hF (Iio i) fun j hj => (ih j hj).2.1) sm
    rw [← eq] at hb
    exact ⟨hb.1,hb.2.1,hb.2.2 D (insert_subset (Or.inr (mem_image_of_mem _ (mem_univ i)))
      (union_subset_union_right _ (image_mono (subset_univ _))))⟩
  have ne (i j) (lt : i < j) : f i ≠ f j :=
    fun e => (ok j).1 (Or.inr ⟨i,lt,e⟩)
  have inj : Function.Injective f := fun i j e => le_antisymm
    (le_of_not_gt (fun lt => ne _ _ lt e.symm)) (le_of_not_gt (fun lt => ne _ _ lt e))
  refine ⟨D,subset_union_left,?_,hp.past f hF _ (fun i _ => (ok i).2.1),fun t => ?_⟩
  · refine le_antisymm ?_ ?_
    · exact (mk_set_le D).trans_eq (by simp only [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0])
    · rw [← mk_ord_toType 𝔠, ← mk_range_eq f inj]
      exact mk_le_mk_of_subset (by rw [show D = F ∪ range f by simp [D]]; exact subset_union_right)
  obtain ⟨i,rfl⟩ := hq t
  exact (ok i).2.2

theorem pairwiseED_insert (ha : F.Pairwise ED) (h : ∀ g ∈ F, ED f g) :
    (insert f F).Pairwise ED := by
  exact ha.insert_of_notMem (fun hx => (h _ hx).ne rfl) fun g hg => ⟨h _ hg,(h _ hg).symm⟩

/-- Theorem 15 with a prescribed, possibly empty, initial ED family. -/
theorem stronglyMADED_extension (h : boundingNumber = 𝔠)
    (ha : F.Pairwise ED) (hc : #F < 𝔠) :
    ∃ D, F ⊆ D ∧ #D = 𝔠 ∧ StronglyMADED D := by
  let Q (u : ℕ → ℕ → ℕ) (D : Set (ℕ → ℕ)) :=
    (∀ i, AvoidsGraphs D (graph (u i))) → ∃ g ∈ D, ∀ i, {n | u i n = g n}.Infinite
  have step (u) (B : Set (ℕ → ℕ)) (hb : B.Pairwise ED) (hs : #B < 𝔠) :
      ∃ f, f ∉ B ∧ (insert f B).Pairwise ED ∧ ∀ D, insert f B ⊆ D → Q u D := by
    by_cases hpos : ∀ i, AvoidsGraphs B (graph (u i))
    · obtain ⟨f,hf,hit⟩ := ed_simultaneous_extension hb (hs.trans_eq h.symm) u hpos
      exact ⟨f,fun mem => (hf f mem).ne rfl,pairwiseED_insert hb hf,
        fun _ sub _ => ⟨f,sub (mem_insert _ _),hit⟩⟩
    obtain ⟨f,hf⟩ := ed_extension_of_lt_b (hs.trans_eq h.symm)
    refine ⟨f,fun mem => (hf f mem).ne rfl,pairwiseED_insert hb hf,fun _ sub h' => ?_⟩
    exact (hpos (fun i => (h' i).mono ((subset_insert _ _).trans sub))).elim
  have ht : #(ℕ → ℕ → ℕ) ≤ 𝔠 := by
    simp only [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0,continuum_power_aleph0,le_refl]
  obtain ⟨D,sub,size,ad,hit⟩ := ed_schedule ht pairwiseED_closed ha hc Q step
  exact ⟨D,sub,size,stronglyMADED_of_hits ad hit⟩

theorem stronglyMADED_of_b_eq_c (h : boundingNumber = 𝔠) :
    ∃ D, StronglyMADED D ∧ #D = 𝔠 := by
  obtain ⟨D,_,size,strong⟩ := stronglyMADED_extension (F := ∅) h
    (by simp) (by simpa using (show (0 : Cardinal) < 𝔠 from aleph0_pos.trans aleph0_lt_continuum))
  exact ⟨D,strong,size⟩

end InfinitaryCombinatorics.MADTheory

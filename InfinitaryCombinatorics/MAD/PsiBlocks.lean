import InfinitaryCombinatorics.MAD.Vietoris

/-!
# The finite-block test for the Vietoris hyperspace of Ψ

Rodrigues–Tomita, as recalled in Guzmán–Hrušák–Rodrigues–Todorčević–Tomita,
arXiv:2004.08760v1, Proposition 2.1. We extract disjoint petals around the
pointwise ultrafilter limit of the finite sets. The persistent part of the
limit in the hyperspace must include its closure, even when it is infinite.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Topology Filter
variable {A : Set (Set ℕ)}

abbrev Block := {s : Set ℕ // s.Finite ∧ s.Nonempty}

/-- Embed finite nonempty sets of isolated points in the full hyperspace. -/
def blockPoint (A : Set (Set ℕ)) (b : Block) : Exp (PsiSpace A) :=
  ⟨nat '' b.val,b.property.2.image _,(b.property.1.image _).isClosed⟩

def blocks (A : Set (Set ℕ)) (C : FinSequence ℕ) (n : ℕ) : Exp (PsiSpace A) :=
  blockPoint A ⟨C.block n,C.finite n,C.nonempty n⟩

theorem blocks_points (C : FinSequence ℕ) (n : ℕ) :
    (blocks A C n).points = nat '' C.block n := rfl

theorem blocks_injective (A : Set (Set ℕ)) (C : FinSequence ℕ) :
    Function.Injective (blocks A C) := by
  intro n m he
  obtain ⟨k,hk⟩ := C.nonempty n
  have h : nat k ∈ (blocks A C m).points := he ▸ mem_image_of_mem _ hk
  obtain ⟨l,hl,hkl⟩ := h
  by_contra hn
  exact disjoint_left.mp (C.disjoint _ _ hn) hk (nat.inj hkl ▸ hl)

theorem blocks_clopen (A : Set (Set ℕ)) (C : FinSequence ℕ) (n : ℕ) :
    IsClopen {blocks A C n} := by
  apply Exp.isClopen_singleton (K := blocks A C n) ((C.finite n).image nat)
  rintro _ ⟨m,_,rfl⟩
  exact ⟨isClosed_singleton,isOpen_singleton_nat _⟩

theorem denseRange_blockPoint (hA : ∀ a ∈ A, a.Infinite) :
    DenseRange (blockPoint A) := by
  apply dense_iff_inter_open.mpr
  rintro V hV ⟨K,hK⟩
  obtain ⟨u,hf,ho,hs,hi,hsub⟩ := Exp.neighbourhood (hV.mem_nhds hK)
  have hh : ∀ U ∈ u, ∃ n : ℕ, nat n ∈ U := by
    intro U hU
    exact (denseRange_nat hA).exists_mem_open (ho _ hU) (hi _ hU).right
  choose! f h using hh
  obtain ⟨x,hx⟩ := K.nonempty
  obtain ⟨U,hU,_⟩ := hs hx
  let b : Block := ⟨f '' u,hf.image _,⟨f U,mem_image_of_mem _ hU⟩⟩
  refine ⟨blockPoint A b, hsub _ ?_ ?_,b,rfl⟩
  · rintro _ ⟨n,⟨W,hW,rfl⟩,rfl⟩
    exact ⟨W,hW,h W hW⟩
  · exact fun W hW => ⟨nat (f W),mem_image_of_mem _ (mem_image_of_mem _ hW),h W hW⟩

private theorem petals {s : ℕ → Block} {p : Ultrafilter ℕ} (hp : (p : Filter ℕ) ≤ atTop)
    (T : Set ℕ) (ht : ∀ i, i ∈ T ↔ ∀ᶠ n in (p : Filter ℕ), i ∈ (s n).val)
    (hne : ∀ᶠ n in (p : Filter ℕ), ((s n).val \ T).Nonempty) :
    ∃ (φ : ℕ → ℕ) (C : FinSequence ℕ), Tendsto φ atTop atTop ∧
      (∀ n, C.block n = (s (φ n)).val \ T) ∧
      ∀ i ∈ T, ∀ᶠ n in atTop, i ∈ (s (φ n)).val := by
  have step (k : ℕ) :
      ∃ j ≥ k, ((s j).val \ T).Nonempty ∧ ∀ i ≤ k, i ∈ T ↔ i ∈ (s j).val := by
    have H : ∀ᶠ j in (p : Filter ℕ), ∀ i ∈ Set.Iic k, i ∈ T ↔ i ∈ (s j).val := by
      refine (eventually_all_finite (finite_Iic k)).2 fun i _ => ?_
      by_cases hi : i ∈ T
      · exact ((ht i).mp hi).mono fun j h => iff_of_true hi h
      · have h : ∀ᶠ j in (p : Filter ℕ), i ∉ (s j).val :=
          not_frequently.mp (mt Ultrafilter.frequently_iff_eventually.mp (mt (ht i).mpr hi))
        exact h.mono fun j h' => iff_of_false hi h'
    exact (((eventually_ge_atTop k).filter_mono hp).and (hne.and H)).exists
  choose f hf hn ht' using step
  choose bound hb using fun i => (s i).property.1.bddAbove
  let k : ℕ → ℕ := Nat.rec 0 fun _ i => max i (bound (f i)) + 1
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun n =>
    Nat.lt_succ_of_le (le_max_left _ _)
  let φ := f ∘ k
  let b := fun n => (s (φ n)).val \ T
  have hd (n m : ℕ) (h : n < m) : Disjoint (b n) (b m) := by
    apply disjoint_left.mpr
    intro i hin him
    have hl : i < k (n+1) := Nat.lt_succ_of_le
      (le_trans (hb _ hin.1) (le_max_right _ _))
    exact him.2 ((ht' (k m) i (le_trans hl.le (hk.monotone h))).mpr him.1)
  let C : FinSequence ℕ := ⟨b,fun n => (s (φ n)).property.1.diff,fun n => hn _,
    fun n m h => (lt_or_gt_of_ne h).elim (hd n m) (fun h' => (hd m n h').symm)⟩
  refine ⟨φ,C,tendsto_atTop_mono (fun n => (hk.id_le n).trans (hf (k n))) tendsto_id,
    fun _ => rfl, fun i hi => ?_⟩
  filter_upwards [eventually_ge_atTop i] with n h
  exact (ht' (k n) i (h.trans (hk.id_le n))).mp hi

private theorem core_hit {s : ℕ → Block} {T : Set ℕ} {p : Filter ℕ}
    (h : ∀ i ∈ T, ∀ᶠ n in p, i ∈ (s n).val)
    {U : Set (PsiSpace A)} (ho : IsOpen U)
    {x : PsiSpace A} (hx : x ∈ closure (nat '' T)) (hu : x ∈ U) :
    ∀ᶠ n in p, ((blockPoint A (s n)).points ∩ U).Nonempty := by
  obtain ⟨_,hm,i,hi,rfl⟩ := mem_closure_iff.mp hx _ ho hu
  exact (h i hi).mono fun n hn => ⟨nat i,mem_image_of_mem _ hn,hm⟩

/-- Passing from disjoint petals to arbitrary finite nonempty blocks does
not require the hyperspace to be first countable. -/
theorem cluster_blockPoint
    (h : ∀ C : FinSequence ℕ, ∃ K, MapClusterPt K atTop (blocks A C)) (s : ℕ → Block) :
    ∃ K, MapClusterPt K atTop (blockPoint A ∘ s) := by
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let T := {i | ∀ᶠ n in (p : Filter ℕ), i ∈ (s n).val}
  let D : Set (PsiSpace A) := closure (nat '' T)
  by_cases ht : ∀ᶠ n in (p : Filter ℕ), (s n).val ⊆ T
  · obtain ⟨n,hn⟩ := ht.exists
    let K : Exp (PsiSpace A) :=
      ⟨D,(((s n).property.2.mono hn).image nat).mono subset_closure,isClosed_closure⟩
    refine ⟨K,cluster_iff_ultrafilter.2 ⟨p,hp,Exp.tendsto_iff.2 ⟨?_,?_⟩⟩⟩
    · intro U _ hU
      exact ht.mono fun i hi => (image_mono hi).trans (subset_closure.trans hU)
    · rintro U ho ⟨x,hx,hu⟩
      exact core_hit (T := T) (s := s) (fun _ hi => hi) ho hx hu
  have hn : ∀ᶠ n in (p : Filter ℕ), ((s n).val \ T).Nonempty :=
    (not_frequently.mp (mt Ultrafilter.frequently_iff_eventually.mp ht)).mono
      fun _ h' => not_subset.mp h'
  obtain ⟨φ,C,hφ,hC,hT⟩ := petals hp T (fun _ => Iff.rfl) hn
  obtain ⟨L,hL⟩ := h C
  obtain ⟨q,hq,hl⟩ := cluster_iff_ultrafilter.mp hL
  let K : Exp (PsiSpace A) := ⟨D ∪ L.points,L.nonempty.mono subset_union_right,
    isClosed_closure.union L.closed⟩
  refine ⟨K,MapClusterPt.of_comp hφ (cluster_iff_ultrafilter.2
    ⟨q,hq,Exp.tendsto_iff.2 ⟨?_,?_⟩⟩)⟩
  · intro U ho hU
    filter_upwards [(Exp.tendsto_iff.mp hl).1 U ho (subset_union_right.trans hU)] with n hn
    rintro _ ⟨i,hi,rfl⟩
    by_cases hit : i ∈ T
    · exact hU (Or.inl (subset_closure (mem_image_of_mem _ hit)))
    · apply hn
      rw [blocks_points,hC]
      exact mem_image_of_mem _ ⟨hi,hit⟩
  · rintro U ho ⟨x,hx,hu⟩
    rcases hx with hx|hx
    · exact (core_hit (s := s ∘ φ) hT ho hx hu).filter_mono hq
    · filter_upwards [(Exp.tendsto_iff.mp hl).2 U ho ⟨x,hx,hu⟩] with n hn
      rw [blocks_points,hC] at hn
      exact hn.mono (inter_subset_inter (image_mono diff_subset) Subset.rfl)

/-- Proposition 2.1: no change of meaning of pseudocompactness, nor a
restriction of the limit to compact sets. The forward implication does
not need density, the reverse only needs infinite members. -/
theorem hyperspace_iff (hA : ∀ a ∈ A, a.Infinite) :
    Pseudocompact (Exp (PsiSpace A)) ↔
      ∀ C : FinSequence ℕ, ∃ K, MapClusterPt K atTop (blocks A C) :=
  ⟨fun h C => h.cluster (blocks_injective A C) (blocks_clopen A C),
    fun h => Pseudocompact.of_dense (denseRange_blockPoint hA) (cluster_blockPoint h)⟩

end InfinitaryCombinatorics.TBE.PsiSpace

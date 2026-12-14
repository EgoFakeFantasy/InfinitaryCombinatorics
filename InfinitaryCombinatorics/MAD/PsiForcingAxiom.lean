import InfinitaryCombinatorics.MAD.PsiUltra
import InfinitaryCombinatorics.MAD.Extension

/-!
# The continuum forcing axiom from universal hyperspace pseudocompactness

An alternative direct proof of (b) → (a) in Guzmán–Hrušák–Rodrigues–
Todorčević–Tomita, arXiv:2004.08760v1, Theorem 2.4. Put maximal antichains
from the prescribed dense sets along different binary paths. Every p-limit
of the *one* sequence of levels forces this very p to meet every dense set.

This also gives Corral–Rodrigues, arXiv:2309.03405v2, Corollary 16 (1)–(6).
No invocation of a base-tree characterization or of an extra set-theoretic
assumption is needed for the equivalences.
-/

namespace InfinitaryCombinatorics
open Set Cardinal Topology Filter MADTheory

/-- A dense set contains a maximal antichain. A finite one is allowed. -/
theorem ModFinDense.maximal {D : Set (Set ℕ)} (h : ModFinDense D) :
    ∃ F ⊆ D, MaximalOn F Set.univ := by
  let S := {F : Set (Set ℕ) | F ⊆ D ∧ ADFamily F}
  have hub : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ B ∈ S, ∀ F ∈ c, F ⊆ B := by
    intro c hc ht
    have hs : ⋃₀ c ⊆ D := sUnion_subset fun _ hF => (hc hF).1
    refine ⟨⋃₀ c,⟨hs,fun _ ha => h.1 _ (hs ha),?_⟩,fun _ hF => subset_sUnion_of_mem hF⟩
    rintro a ⟨F,hF,ha⟩ b ⟨G,hG,hb⟩ hab
    rcases eq_or_ne F G with rfl|hne
    · exact (hc hG).2.2 _ ha _ hb hab
    rcases ht hF hG hne with he|he
    · exact (hc hG).2.2 _ (he ha) _ hb hab
    · exact (hc hF).2.2 _ ha _ (he hb) hab
  obtain ⟨F,hf⟩ := zorn_subset S hub
  refine ⟨F,hf.1.1,maximalOn_univ_iff.mpr ⟨hf.1.2,fun A ha => ?_⟩⟩
  obtain ⟨B,hb,hs⟩ := h.2 A ha
  by_contra hn
  have ho : B ∈ Orthogonal F := by
    intro a hm
    have ht : (A ∩ a).Finite := not_infinite.mp (fun he => hn ⟨a,hm,he⟩)
    exact (ht.union hs).subset fun n he => by
      by_cases hx : n ∈ A
      · exact Or.inl ⟨hx,he.2⟩
      · exact Or.inr ⟨he.1,hx⟩
  have hm : insert B F ∈ S := ⟨insert_subset hb hf.1.1,
    ad_insert_orthogonal hf.1.2 (h.1 _ hb) ho⟩
  have hB : B ∈ F := hf.2 hm (subset_insert _ _) (mem_insert _ _)
  exact h.1 _ hb (by simpa using ho B hB)

namespace TBE.PsiSpace

/-- A sequence of disjoint finite levels carrying continuum many selectors
with pairwise almost disjoint ranges. -/
theorem binary_selectors :
    ∃ (C : FinSequence ℕ) (f : Set ℕ → ℕ → ℕ),
      (∀ i n, f i n ∈ C.block n) ∧ (∀ i, Function.Injective (f i)) ∧
      ∀ i j, i ≠ j → (range (f i) ∩ range (f j)).Finite := by
  classical
  let e : ℕ × Finset ℕ ≃ ℕ := Classical.choice inferInstance
  let f (s : Set ℕ) (n : ℕ) := e (n,((finite_le_nat n).inter_of_right s).toFinset)
  have agree {s t : Set ℕ} {n m : ℕ} (h : f s n = f t m) :
      n = m ∧ ∀ i ≤ n, i ∈ s ↔ i ∈ t := by
    have eq : n = m := congrArg Prod.fst (e.injective h)
    subst m
    have eq' := congrArg Prod.snd (e.injective h)
    exact ⟨rfl,fun i hi => by simpa [hi] using
      (show i ∈ ((finite_le_nat n).inter_of_right s).toFinset ↔
        i ∈ ((finite_le_nat n).inter_of_right t).toFinset from
        (congrArg (fun S : Finset ℕ => i ∈ S) eq').to_iff)⟩
  let L (n : ℕ) := range (fun s => f s n)
  have hl (n : ℕ) : (L n).Finite := by
    apply (((Finset.range (n+1)).powerset.finite_toSet).image
      (fun S => e (n,S))).subset
    rintro _ ⟨s,rfl⟩
    refine ⟨((finite_le_nat n).inter_of_right s).toFinset,?_,rfl⟩
    apply Finset.mem_powerset.mpr
    intro i hi
    have hm : i ∈ s ∧ i ≤ n := by simpa using hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hm.2)
  have hd (n m : ℕ) (hne : n ≠ m) : Disjoint (L n) (L m) := by
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,h⟩
    exact hne (agree h.symm).1
  refine ⟨⟨L,hl,fun _ => range_nonempty _,hd⟩,f,fun s _ => mem_range_self s,
    fun _ _ _ h => (agree h).1,?_⟩
  intro s t ne
  obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) :=
    by_contradiction fun h => ne (Set.ext fun i => by_contradiction fun hn => h ⟨i,hn⟩)
  apply ((finite_lt_nat i).image (f s)).subset
  rintro _ ⟨⟨n,rfl⟩,⟨m,h⟩⟩
  exact ⟨n,lt_of_not_ge fun hn => hi ((agree h.symm).2 _ hn),rfl⟩

/-- A p-limit must register the lifted prescribed cell on *every* coded
path. An arbitrary selector need not itself converge to a member of K. -/
theorem path_readback {C : FinSequence ℕ} {f : ℕ → ℕ} {F M : Set (Set ℕ)}
    (hf : ∀ n, f n ∈ C.block n) (hinj : Function.Injective f)
    (hF : MaximalOn F Set.univ) (hM : ADFamily M) (he : ∀ B ∈ F, f '' B ∈ M)
    {p : FreeUltra} {K : Exp (PsiSpace M)}
    (ht : Tendsto (blocks M C) (p.val : Filter ℕ) (𝓝 K)) :
    ∃ B ∈ F, B ∈ p.val := by
  obtain ⟨L,hL,rfl⟩ :=
    cluster_branches (cluster_iff_ultrafilter.mpr ⟨p.val,p.property,ht⟩)
  obtain ⟨hu,hl⟩ := (blocks_tendsto_iff p.property hL).mp ht
  have hhit : ∃ a ∈ L, (a.val ∩ range f).Infinite := by
    by_contra hn
    have hx : inside C (range f)ᶜ ∈ p.val := by
      apply hu
      intro a ha
      rw [diff_compl]
      exact not_infinite.mp (fun hh => hn ⟨a,ha,hh⟩)
    obtain ⟨n,hn'⟩ := Filter.nonempty_of_mem hx
    exact hn' (hf n) (mem_range_self _)
  obtain ⟨a,ha,hx⟩ := hhit
  obtain ⟨B,hB,hi⟩ := (maximalOn_univ_iff.mp hF).2 _ hx.preimage'
  have heq : a.val = f '' B := by
    by_contra hn
    apply (hi.image hinj.injOn)
    exact (hM.2 _ a.property _ (he B hB) hn).subset (by
      rintro _ ⟨n,⟨hn,hb⟩,rfl⟩
      exact ⟨hn,mem_image_of_mem _ hb⟩)
  refine ⟨B,hB,mem_of_superset (hl a ha) ?_⟩
  rw [heq]
  rintro n ⟨_,⟨m,hm,rfl⟩,hn⟩
  have hmn : m = n := by
    by_contra hne
    exact disjoint_left.mp (C.disjoint _ _ hne) (hf m) hn
  exact hmn ▸ hm

/-- Encode arbitrary dense requirements by a *single* continuum-sized MAD
family and a single sequence of finite sets. All free limits pay the same
requirements with the very same ultrafilter. -/
theorem encode_dense (D : Set ℕ → Set (Set ℕ)) (hd : ∀ i, ModFinDense (D i)) :
    ∃ (M : Set (Set ℕ)) (C : FinSequence ℕ), MAD M ∧ #M = 𝔠 ∧
      ∀ (p : FreeUltra) (K : Exp (PsiSpace M)),
        Tendsto (blocks M C) (p.val : Filter ℕ) (𝓝 K) → ∀ i, ∃ B ∈ D i, B ∈ p.val := by
  classical
  choose F hs hm using fun i => (hd i).maximal
  obtain ⟨C,f,hf,hi,ht⟩ := binary_selectors
  let B := {a : Set ℕ | ∃ i, ∃ b ∈ F i, f i '' b = a}
  have hin (i b) (hb : b ∈ F i) : f i '' b ∈ B := ⟨i,b,hb,rfl⟩
  have gap (i j : Set ℕ) (hne : i ≠ j) (a b : Set ℕ) :
      (f i '' a ∩ f j '' b).Finite :=
    (ht i j hne).subset (inter_subset_inter (image_subset_range _ _)
      (image_subset_range _ _))
  have ad : ADFamily B := by
    constructor
    · rintro _ ⟨i,b,hb,rfl⟩
      exact ((hm i).1.1 _ hb).image (hi i).injOn
    · rintro _ ⟨i,a,ha,rfl⟩ _ ⟨j,b,hb,rfl⟩ ne
      by_cases h : i = j
      · subst j
        rw [← image_inter (hi i)]
        exact ((hm i).1.2 _ ha _ hb (fun h' => ne (h' ▸ rfl))).image _
      exact gap i j h a b
  have hh (i : Set ℕ) : (F i).Nonempty := by
    obtain ⟨a,ha,_⟩ := (maximalOn_univ_iff.mp (hm i)).2 _ infinite_univ
    exact ⟨a,ha⟩
  choose g hg using hh
  let k (i : Set ℕ) := f i '' g i
  have hk : Function.Injective k := by
    intro i j eq
    by_contra hne
    have hfin : (k i ∩ k j).Finite := gap i j hne _ _
    rw [← eq,inter_self] at hfin
    exact ad.1 _ (hin i _ (hg i)) hfin
  obtain ⟨M,hM,hm'⟩ := exists_mad_extension
    (infinite_ad_iff B |>.mpr ⟨(infinite_range_of_injective hk).mono
      (range_subset_iff.mpr (fun i => hin i _ (hg i))),ad⟩)
  refine ⟨M,C,hm',?_,fun p K hK i => ?_⟩
  · have hu : #M ≤ #(Set ℕ) := mk_set_le _
    have hl : #(Set ℕ) ≤ #M :=
      mk_le_of_injective (f := fun i => (⟨k i, hM (hin i _ (hg i))⟩ : M))
        (fun _ _ he => hk (congrArg Subtype.val he))
    exact (le_antisymm hu hl).trans mk_set_nat
  · obtain ⟨a,ha,hp⟩ := path_readback (hf i) (hi i) (hm i) hm'.1.2
      (fun a ha => hM (hin i a ha)) (p := p) hK
    exact ⟨a,hs i ha,hp⟩

theorem continuum_FA_iff : ModFinFA (Set ℕ) ↔ 𝔠 < novakOmegaStar := by
  rw [modFinFA_iff_lt_novak, mk_set_nat]

/-- For a fixed family the witness p need only work for this M. -/
theorem some_p_of_novak {M : Set (Set ℕ)} (hm : MAD M) (h : 𝔠 < novakOmegaStar) :
    ∃ p : FreeUltra, PPseudocompact p (Exp (PsiSpace M)) := by
  have h' : #(ℕ → ℕ) < novakOmegaStar := by simpa using h
  obtain ⟨p,_,hp⟩ := (simultaneous_exp_iff hm.1.2.1 Set.univ).mp
    (simultaneous_of_lt_novak hm h')
  exact ⟨p,hp⟩

/-- It suffices to test MAD families of size continuum. -/
theorem large_hyperspaces_iff :
    (∀ M : Set (Set ℕ), MAD M → #M = 𝔠 → Pseudocompact (Exp (PsiSpace M))) ↔
      𝔠 < novakOmegaStar := by
  constructor
  · intro h
    apply continuum_FA_iff.mp
    apply modFinFA_iff_ultra.mpr
    intro D hd
    obtain ⟨M,C,hm,hcard,he⟩ := encode_dense D hd
    obtain ⟨K,hK⟩ := (hyperspace_iff hm.1.2.1).mp (h M hm hcard) C
    obtain ⟨q,hq,ht⟩ := cluster_iff_ultrafilter.mp hK
    exact ⟨⟨q,hq⟩,he ⟨q,hq⟩ K ht⟩
  · intro h M hm _
    obtain ⟨_,hp⟩ := some_p_of_novak hm h
    exact hp.pseudocompact

theorem all_hyperspaces_iff :
    (∀ M : Set (Set ℕ), MAD M → Pseudocompact (Exp (PsiSpace M))) ↔
      𝔠 < novakOmegaStar :=
  ⟨fun h => large_hyperspaces_iff.mp fun M hm _ => h M hm,
    fun h M hm => by
      obtain ⟨_,hp⟩ := some_p_of_novak hm h
      exact hp.pseudocompact⟩

theorem all_p_exp_iff :
    (∀ M : Set (Set ℕ), MAD M → ∃ p : FreeUltra, PPseudocompact p (Exp (PsiSpace M))) ↔
      𝔠 < novakOmegaStar := by
  constructor
  · intro h
    apply all_hyperspaces_iff.mp
    intro M hm
    obtain ⟨_,hp⟩ := h M hm
    exact hp.pseudocompact
  · exact fun h _ hm => some_p_of_novak hm h

theorem all_p_psi_iff :
    (∀ M : Set (Set ℕ), MAD M → ∃ p : FreeUltra, PPseudocompact p (PsiSpace M)) ↔
      𝔠 < novakOmegaStar := by
  simpa only [Exp.pPseudo_iff] using all_p_exp_iff

theorem all_simultaneous_iff :
    (∀ M : Set (Set ℕ), MAD M → SimultaneousPseudo (ℕ → ℕ) Set.univ (PsiSpace M)) ↔
      𝔠 < novakOmegaStar := by
  simp_rw [← all_p_psi_iff]
  exact forall_congr' fun M => forall_congr' fun hm => by
    simpa using simultaneous_iff hm.1.2.1 Set.univ

end TBE.PsiSpace
end InfinitaryCombinatorics

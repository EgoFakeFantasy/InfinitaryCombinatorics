import InfinitaryCombinatorics.MAD.UltraChain
import InfinitaryCombinatorics.MAD.PsiUltra
import InfinitaryCombinatorics.MAD.Extension

/-!
# A single free ultrafilter for all rows of Ψ and exp(Ψ)

Guzmán–Hrušák–Rodrigues–Todorčević–Tomita, arXiv:2004.08760,
Theorem 3.1 and Corollary 3.2. We schedule *all* functions, allowing
large constant fibres rather than assuming selective ultrafilters.
No increase of the size of an already maximal seed is required.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Cardinal Topology Filter MADTheory

variable {A : Set (Set ℕ)} {p : FreeUltra} {f : ℕ → ℕ}

/-- A row is constant or captured by a member, on a U-large set. -/
def Settled (p : FreeUltra) (f : ℕ → ℕ) (A : Set (Set ℕ)) : Prop :=
  (∃ k, {n | f n = k} ∈ p.val) ∨ ∃ a ∈ A, f ⁻¹' a ∈ p.val

theorem Settled.mono {B : Set (Set ℕ)} (h : Settled p f A) (hs : A ⊆ B) :
    Settled p f B := by
  rcases h with h | ⟨a,ha,he⟩
  · exact Or.inl h
  exact Or.inr ⟨a,hs ha,he⟩

theorem eventually_away (h : ¬ ∃ k, {n | f n = k} ∈ p.val)
    {S : Set ℕ} (hs : S.Finite) : ∀ᶠ n in (p.val : Filter ℕ), f n ∉ S := by
  have h' : ∀ᶠ n in (p.val : Filter ℕ), ∀ k ∈ S, f n ≠ k :=
    (eventually_all_finite hs).mpr fun k _ =>
      Ultrafilter.compl_mem_iff_notMem.mpr (show {n | f n = k} ∉ p.val from fun hk => h ⟨k,hk⟩)
  exact h'.mono fun n hn hm => hn (f n) hm rfl

theorem settled_iff_tendsto :
    Settled p f A ↔ ∃ x : PsiSpace A, Tendsto (nat ∘ f) (p.val : Filter ℕ) (𝓝 x) := by
  constructor
  · intro h
    by_cases he : ∃ k, {n | f n = k} ∈ p.val
    · obtain ⟨k,hk⟩ := he
      refine ⟨nat k,tendsto_nhds.mpr fun U _ hu => ?_⟩
      filter_upwards [show ∀ᶠ n in (p.val : Filter ℕ), f n = k from hk] with n hn
      change nat (f n) ∈ U
      exact hn.symm ▸ hu
    obtain ⟨a,ha,hf⟩ := h.resolve_left he
    refine ⟨point ⟨a,ha⟩,fun U hu => ?_⟩
    obtain ⟨F,hF⟩ := mem_nhds_point_iff.mp hu
    change ∀ᶠ n in (p.val : Filter ℕ), nat (f n) ∈ U
    filter_upwards [show ∀ᶠ n in (p.val : Filter ℕ), f n ∈ a from hf,
      eventually_away he F.finite_toSet] with n hn ht
    exact hF (inl_mem_basic_iff.mpr ⟨hn,ht⟩)
  · rintro ⟨x,hx⟩
    cases x with
    | nat k =>
      refine Or.inl ⟨k,?_⟩
      have h : ∀ᶠ n in (p.val : Filter ℕ), (nat (f n) : PsiSpace A) ∈ {nat k} :=
        hx ((isOpen_singleton_nat k).mem_nhds rfl)
      exact h.mono fun _ hn => nat.inj (mem_singleton_iff.mp hn)
    | point a =>
      refine Or.inr ⟨a.val,a.property,?_⟩
      have h : ∀ᶠ n in (p.val : Filter ℕ), nat (f n) ∈ basic a ∅ :=
        hx ((isOpen_basic a ∅).mem_nhds (mem_basic a ∅))
      exact h.mono fun _ hn => (inl_mem_basic_iff.mp hn).1

theorem pPseudo_exp_iff_settled (ha : ∀ a ∈ A, a.Infinite) :
    PPseudocompact p (Exp (PsiSpace A)) ↔ ∀ g, Settled p g A := by
  rw [Exp.pPseudo_iff,pPseudo_iff_dense (denseRange_nat ha) isOpen_singleton_nat]
  exact forall_congr' fun _ => settled_iff_tendsto.symm

/-- The one-step escape. The key pseudo lies in U: its image actually
settles the original row, not merely some subsequence. -/
theorem disjoint_image_of_unsettled (hc : #A < p.pseudoNumber) (hn : ¬ Settled p f A) :
    ∃ b ∈ p.val, (f '' b).Infinite ∧ f '' b ∈ Orthogonal A := by
  have h (a : A) : (f ⁻¹' a.val)ᶜ ∈ p.val :=
    Ultrafilter.compl_mem_iff_notMem.mpr fun hh => hn (Or.inr ⟨_,a.property,hh⟩)
  obtain ⟨b,hb,hs⟩ := p.bounds_of_index (f := fun a : A => (f ⁻¹' a.val)ᶜ) h hc
  refine ⟨b,hb,?_,?_⟩
  · intro hfin
    obtain ⟨n,hm,hx⟩ := ((show ∀ᶠ n in (p.val : Filter ℕ), n ∈ b from hb).and
      (eventually_away (p := p) (f := f) (fun e => hn (Or.inl e)) hfin)).exists
    exact hx (mem_image_of_mem _ hm)
  intro a ha
  apply ((hs ⟨a,ha⟩).image f).subset
  rintro _ ⟨⟨n,hn',rfl⟩,hm⟩
  exact ⟨n,⟨hn',fun hg => hg hm⟩,rfl⟩

theorem mad_of_settled (ha : R0.AlmostDisjoint A) (h : ∀ g, Settled p g A) : MAD A := by
  refine ⟨ha,fun s hs => ?_⟩
  let e := hs.natEmbedding s
  let g (i : ℕ) := (e i).val
  have hg : Function.Injective g := fun i j hij => e.injective (Subtype.ext hij)
  have hp (B : Set ℕ) (hb : B ∈ p.val) : (g '' B).Infinite :=
    (FreeUltra.infinite (p := p) hb).image hg.injOn
  rcases h g with ⟨k,hk⟩ | ⟨a,ha',hx⟩
  · exact (hp _ hk ((finite_singleton k).subset (image_subset_iff.mpr fun _ he => he))).elim
  exact ⟨a,ha',(hp _ hx).mono (image_subset_iff.mpr fun i hi => ⟨(e i).property,hi⟩)⟩

/-- Theorem 3.1, at the *given* ultrafilter. -/
theorem pPseudo_of_lt_internal (ha : MAD A) (hc : #A < p.pseudoNumber) :
    PPseudocompact p (Exp (PsiSpace A)) := by
  refine (pPseudo_exp_iff_settled ha.1.2.1).mpr fun g => ?_
  by_contra he
  obtain ⟨b,_,hi,ho⟩ := disjoint_image_of_unsettled hc he
  obtain ⟨a,hm,hx⟩ := ha.2 _ hi
  exact hx (ho a hm)

theorem hyperspace_of_lt_internal (ha : MAD A) (hc : #A < p.pseudoNumber) :
    Pseudocompact (Exp (PsiSpace A)) :=
  (pPseudo_of_lt_internal ha hc).pseudocompact

/-- Corollary 3.2 with the same U throughout. The output size need
not be 𝔠; the seed itself may already be MAD. -/
theorem pPseudo_extension (hp : p.pseudoNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ PPseudocompact p (Exp (PsiSpace D)) := by
  have hcard : #(ℕ → ℕ) ≤ 𝔠 := by
    simp only [mk_arrow,mk_nat,lift_id,aleph0_power_aleph0,le_refl]
  have step (g : ℕ → ℕ) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B) (h : #B < 𝔠) :
      ∃ b, ADFamily (insert b B) ∧ ∀ D, insert b B ⊆ D → Settled p g D := by
    by_cases hs : Settled p g B
    · obtain ⟨b,hb'⟩ := hb.1.nonempty
      exact ⟨b,by simpa only [insert_eq_of_mem hb'] using! hb.2,
        fun _ he => hs.mono ((subset_insert _ _).trans he)⟩
    obtain ⟨b,hb',hi,ho⟩ := disjoint_image_of_unsettled (h.trans_eq hp.symm) hs
    refine ⟨g '' b,ad_insert_orthogonal hb.2 hi ho,fun D hD => Or.inr
      ⟨_,hD (mem_insert _ _),?_⟩⟩
    exact mem_of_superset (show b ∈ (p.val : Filter ℕ) from hb') fun _ hx => mem_image_of_mem g hx
  obtain ⟨D,hs,hd,he⟩ := run_ad hcard (Settled p) ha hc step
  exact ⟨D,hs,mad_of_settled hd he,(pPseudo_exp_iff_settled hd.2.1).mpr he⟩

theorem hyperspace_extension_of_internal (hp : p.pseudoNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ Pseudocompact (Exp (PsiSpace D)) := by
  obtain ⟨D,hD,hm,he⟩ := pPseudo_extension hp ha hc
  exact ⟨D,hD,hm,he.pseudocompact⟩

end InfinitaryCombinatorics.TBE.PsiSpace

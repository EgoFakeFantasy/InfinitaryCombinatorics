import InfinitaryCombinatorics.MAD.KatetovRestriction
import InfinitaryCombinatorics.MAD.Spectrum

/-!
# Fibre sums as lower bounds for MAD ideals

Hrušák–García Ferreira, *Ordering MAD families a la Katětov*, §2,
pp. 1338–1339, in particular Proposition 2.2. A fibre carries an
actual copy of the prescribed old ideal, not merely a matching family
of the same size. The reduction into that copy is an injection.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants SetIdeal

variable {A B C : Set (Set ℕ)} {P : Set ℕ → Set (Set ℕ)}

/-- Literal refinement; each new row is contained in an old row. -/
def RowRefines (B A : Set (Set ℕ)) : Prop := ∀ b ∈ B, ∃ a ∈ A, b ⊆ a

theorem RowRefines.trans (h : RowRefines C B) (g : RowRefines B A) :
    RowRefines C A := by
  intro c hc
  obtain ⟨b,hb,s⟩ := h c hc
  obtain ⟨a,ha,t⟩ := g b hb
  exact ⟨a,ha,s.trans t⟩

theorem RowRefines.identity (h : RowRefines B A) (ha : MAD A) :
    KatetovMap (generatedIdeal B) (generatedIdeal A) id := by
  refine generated_below_of_small (generated_admissible ha.1) ?_
  intro b hb
  obtain ⟨a,ha',s⟩ := h b hb
  exact (inIdeal_of_mem ha').mono s

theorem refinement_rows (hp : ∀ a ∈ A, MaximalOn (P a) a) :
    RowRefines (refinement A P) A := by
  intro b hb
  obtain ⟨a,ha,hm⟩ := mem_refinement.mp hb
  exact ⟨a,ha,(hp a ha).2.1 _ hm⟩

/-- Tallness of the old ideal can be used even if the map has finite range
on the escape set. -/
theorem large_pullback (hb : MAD B) (f : ℕ → ℕ) {y : Set ℕ} (hi : y.Infinite) :
    ∃ s, InIdeal B s ∧ (y ∩ f ⁻¹' s).Infinite := by
  rcases (f '' y).finite_or_infinite with h | h
  · exact ⟨_,inIdeal_of_finite B h,hi.mono fun _ hx => ⟨hx,mem_image_of_mem _ hx⟩⟩
  obtain ⟨s,hs,hit⟩ := hb.2 _ h
  refine ⟨s,inIdeal_of_mem hs,Infinite.of_image f (Infinite.mono ?_ hit)⟩
  rintro _ ⟨⟨n,hn,rfl⟩,hn'⟩
  exact ⟨n,⟨hn,hn'⟩,rfl⟩

/-- Ordinary Katětov incomparability of the generated ideals, not a failure
only for finite-to-one maps. -/
def KatetovIncomparable (A B : Set (Set ℕ)) : Prop :=
  ¬ Katetov (generatedIdeal A) (generatedIdeal B) ∧
  ¬ Katetov (generatedIdeal B) (generatedIdeal A)

namespace KatetovSum

theorem singleton_maximal {a : Set ℕ} (ha : a.Infinite) : MaximalOn {a} a := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro _ rfl
    exact ha
  · rintro _ rfl _ rfl ne
    exact (ne rfl).elim
  · rintro _ rfl
    exact Subset.rfl
  exact fun u sub hi => ⟨a,mem_singleton _,hi.mono fun _ m => ⟨m,sub m⟩⟩


/-- Keep the actual row embedding attached to an arbitrary prescribed
fibre, including its range and its inverse on sets. -/
theorem copy_on (hb : MAD B) {a : Set ℕ} (ha : a.Infinite) :
    ∃ e : ℕ → ℕ, Function.Injective e ∧ range e = a ∧
      MaximalOn (Set.image e '' B) a := by
  letI : Infinite a := ha.to_subtype
  let d : ℕ ≃ a := Classical.choice inferInstance
  let e (n) := (d n).val
  have hi : Function.Injective e := Subtype.val_injective.comp d.injective
  have hr : range e = a := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨n,rfl⟩
      exact (d n).property
    intro n hn
    obtain ⟨k,hk⟩ := d.surjective ⟨n,hn⟩
    exact ⟨k,congrArg Subtype.val hk⟩
  refine ⟨e,hi,hr,⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨b,hb',rfl⟩
    exact (hb.1.2.1 b hb').image hi.injOn
  · rintro _ ⟨b,m,rfl⟩ _ ⟨c,n,rfl⟩ ne
    rw [← image_inter hi]
    exact (hb.1.2.2 _ m _ n (fun h => ne (congrArg (Set.image e) h))).image _
  · rintro _ ⟨b,_,rfl⟩
    exact (image_subset_range _ _).trans hr.subset
  intro t ht ht'
  obtain ⟨b,m,hit⟩ := hb.2 _ (ht'.preimage (ht.trans hr.symm.subset))
  refine ⟨_,mem_image_of_mem (Set.image e) m,(hit.image hi.injOn).mono ?_⟩
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨hn.1,mem_image_of_mem _ hn.2⟩

/-- Restriction to a single summand witnesses both a Katětov–Blass
reduction and the image condition of a strong Katětov map. -/
theorem summand_map (ha : ADFamily A) (hp : ∀ a ∈ A, MaximalOn (P a) a)
    {a : Set ℕ} (m : a ∈ A) {e : ℕ → ℕ} (he : Function.Injective e)
    (hr : range e = a) (eq : P a = Set.image e '' B) :
    StrongKatetovMap (generatedIdeal (refinement A P)) (generatedIdeal B) e := by
  refine ⟨katetovMap_generated_iff.mpr ⟨fun n => inIdeal_of_finite _
    (show (e ⁻¹' {n}).Finite from (finite_singleton n).preimage he.injOn),?_⟩,?_⟩
  · intro t ht
    obtain ⟨u,hu,hm⟩ := mem_refinement.mp ht
    by_cases h : u = a
    · subst u
      rw [eq] at hm
      obtain ⟨b,hb,rfl⟩ := hm
      rw [preimage_image_eq _ he]
      exact inIdeal_of_mem hb
    refine inIdeal_of_finite _ (((ha.2 u hu a m h).preimage he.injOn).subset ?_)
    exact fun n hn => ⟨(hp u hu).2.1 _ hm hn,hr.subset (mem_range_self n)⟩
  intro t ht
  apply InIdeal.image ht
  intro b hb
  exact inIdeal_of_mem (mem_refinement.mpr ⟨a,m,eq.symm ▸ mem_image_of_mem (Set.image e) hb⟩)

/-- The same refinement is below the outer family by identity and below
each fibre by its own injection. -/
theorem assemble (ha : MAD A) (B : A → Set (Set ℕ)) (hb : ∀ a, MAD (B a)) :
    ∃ U, MAD U ∧ RowRefines U A ∧ #A ≤ #U ∧
      ∀ a, ∃ e : ℕ → ℕ, Function.Injective e ∧ range e = a.val ∧
        StrongKatetovMap (generatedIdeal U) (generatedIdeal (B a)) e ∧
        ∀ b ∈ B a, e '' b ∈ U := by
  classical
  choose e hi hr hm using fun a : A => copy_on (hb a) (ha.1.2.1 _ a.property)
  let P := Function.extend (Subtype.val : A → Set ℕ)
    (fun a => Set.image (e a) '' B a) (fun _ => ∅)
  have eq (a : A) : P a.val = Set.image (e a) '' B a := Subtype.val_injective.extend_apply _ _ _
  have hp : ∀ a ∈ A, MaximalOn (P a) a := by
    intro a m
    rw [eq ⟨a,m⟩]
    exact hm _
  exact ⟨_,refinement_mad ha hp,refinement_rows hp,refinement_card_ge ha.1.2 hp,
    fun a => ⟨e a,hi a,hr a,summand_map ha.1.2 hp a.property (hi a) (hr a) (eq a),
      fun b h => mem_refinement.mpr ⟨_,a.property,(eq a).symm ▸ mem_image_of_mem _ h⟩⟩⟩

end KatetovSum

/-- Each listed family is carried row by row into the same lower bound. -/
theorem mad_common_lower_rows {ι : Type} (B : ι → Set (Set ℕ)) (ht : #ι ≤ 𝔠)
    (hb : ∀ i, MAD (B i)) :
    ∃ U : Set (Set ℕ), MAD U ∧ #U = 𝔠 ∧ ∀ i, ∃ e : ℕ → ℕ, Function.Injective e ∧
      StrongKatetovMap (generatedIdeal U) (generatedIdeal (B i)) e ∧
      ∀ b ∈ B i, e '' b ∈ U := by
  classical
  obtain ⟨A,ha,he⟩ := spectrum_max.1
  obtain ⟨j⟩ := (Cardinal.le_def ι A).mp (ht.trans_eq he.symm)
  let F := Function.extend j B (fun _ => A)
  have eq (i) : F (j i) = B i := j.injective.extend_apply _ _ _
  have good (a : A) : MAD (F a) := by
    by_cases h : ∃ i, j i = a
    · obtain ⟨i,rfl⟩ := h
      rw [eq]
      exact hb i
    simp only [F,Function.extend,dif_neg h]
    exact ha
  obtain ⟨U,hu,_,le,red⟩ := KatetovSum.assemble ha F good
  refine ⟨U,hu,le_antisymm (spectrum_bounds ⟨_,hu,rfl⟩).2 (he.ge.trans le),fun i => ?_⟩
  obtain ⟨e,inj,_,map⟩ := red (j i)
  rw [eq] at map
  exact ⟨e,inj,map⟩

/-- Hrušák–García Ferreira, Proposition 2.2, with one common family for
all the injective reductions. The list may also be empty. -/
theorem mad_common_lower {ι : Type} (B : ι → Set (Set ℕ)) (ht : #ι ≤ 𝔠)
    (hb : ∀ i, MAD (B i)) :
    ∃ U : Set (Set ℕ), MAD U ∧ #U = 𝔠 ∧ ∀ i,
      KatetovBlass (generatedIdeal U) (generatedIdeal (B i)) ∧
      StrongKatetov (generatedIdeal U) (generatedIdeal (B i)) := by
  obtain ⟨U,hu,hc,red⟩ := mad_common_lower_rows B ht hb
  refine ⟨U,hu,hc,fun i => ?_⟩
  obtain ⟨e,inj,map,_⟩ := red i
  exact ⟨⟨e,fun _ h => h.preimage inj.injOn,map.1⟩,e,map⟩

end InfinitaryCombinatorics.MADTheory

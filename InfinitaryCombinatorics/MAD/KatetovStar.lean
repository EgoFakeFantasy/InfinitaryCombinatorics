import InfinitaryCombinatorics.MAD.KatetovDescent
import InfinitaryCombinatorics.MAD.Partition

/-!
# Single-row Katětov reductions

Hrušák–García Ferreira, *Ordering MAD families a la Katětov*,
Definition 5.2 and Theorem 5.3. Distinguish the printed single-row
test from the finite-to-one or injective version. With arbitrary maps
an omitted point of the source is an escape for the constant map.
Consequently strict descent **from** the prescribed MAD needs a
covering convention; chains and antichains *below* it do not.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants SetIdeal

variable {A B C : Set (Set ℕ)} {e f : ℕ → ℕ}

/-- Definition 5.2 tests one member, not a finite union, on the right. -/
def KatetovStarMap (A B : Set (Set ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ a ∈ A, ∃ b ∈ B, AlmostSubset (f ⁻¹' a) b

def KatetovStar (A B : Set (Set ℕ)) : Prop :=
  ∃ f, KatetovStarMap A B f

def InjectiveStar (A B : Set (Set ℕ)) : Prop :=
  ∃ f, Function.Injective f ∧ KatetovStarMap A B f

theorem RowRefines.injectiveStar (h : RowRefines A B) : InjectiveStar A B := by
  refine ⟨id,Function.injective_id,?_⟩
  intro a ha
  obtain ⟨b,hb,t⟩ := h a ha
  exact ⟨b,hb,almostSubset_of_subset t⟩

theorem InjectiveStar.star : InjectiveStar A B → KatetovStar A B :=
  fun ⟨f,_,h⟩ => ⟨f,h⟩

theorem InjectiveStar.trans (h : InjectiveStar A B) (g : InjectiveStar B C) :
    InjectiveStar A C := by
  obtain ⟨f,hf,p⟩ := h
  obtain ⟨e,he,q⟩ := g
  refine ⟨f ∘ e,hf.comp he,?_⟩
  intro a ha
  obtain ⟨b,hb,u⟩ := p a ha
  obtain ⟨c,hc,v⟩ := q b hb
  refine ⟨c,hc,AlmostSubset.trans ?_ v⟩
  exact (show (f ⁻¹' a \ b).Finite from u).preimage (f := e) he.injOn

theorem KatetovStar.katetov (h : KatetovStar A B) (cover : ⋃₀ A = Set.univ) :
    Katetov (generatedIdeal A) (generatedIdeal B) := by
  obtain ⟨f,hf⟩ := h
  have mem (a) (ha : a ∈ A) : InIdeal B (f ⁻¹' a) := by
    obtain ⟨b,hb,t⟩ := hf a ha
    exact ⟨{b},finite_singleton b,singleton_subset_iff.mpr hb,by simpa using! t⟩
  refine ⟨f,katetovMap_generated_iff.mpr ⟨fun n => ?_,mem⟩⟩
  obtain ⟨a,ha,m⟩ := mem_sUnion.mp (cover.symm ▸ mem_univ n : n ∈ ⋃₀ A)
  exact (mem a ha).mono (preimage_mono (singleton_subset_iff.mpr m))

/-- A constant witnesses the raw member test whenever one point was omitted. -/
theorem star_of_omitted (hm : ⋃₀ A ≠ Set.univ) (hb : B.Nonempty) : KatetovStar A B := by
  obtain ⟨n,h⟩ := not_forall.mp (mt eq_univ_of_forall hm)
  obtain ⟨b,hb⟩ := hb
  exact ⟨fun _ => n,fun a ha =>
    ⟨b,hb,almostSubset_of_subset fun _ hn => (h (mem_sUnion.mpr ⟨a,ha,hn⟩)).elim⟩⟩

theorem InjectiveStar.katetov : InjectiveStar A B →
    Katetov (generatedIdeal A) (generatedIdeal B) := by
  rintro ⟨f,hf,g⟩
  refine ⟨f,katetovMap_generated_iff.mpr ⟨fun n => inIdeal_of_finite _
    (show (f ⁻¹' {n}).Finite from (finite_singleton n).preimage hf.injOn),?_⟩⟩
  intro a ha
  obtain ⟨b,hb,t⟩ := g a ha
  exact ⟨{b},finite_singleton b,singleton_subset_iff.mpr hb,by simpa using! t⟩

/-- Complete the union by a finite edit of the representatives.
Both comparison maps are identity. -/
theorem star_cover (ha : MAD A) :
    ∃ B, MAD B ∧ #B = #A ∧ ⋃₀ B = Set.univ ∧ InjectiveStar A B ∧ InjectiveStar B A := by
  classical
  have ht : ((⋃₀ A)ᶜ).Finite := by
    by_contra hi
    obtain ⟨a,h,hx⟩ := ha.2 _ hi
    obtain ⟨n,hn,hn'⟩ := hx.nonempty
    exact hn (mem_sUnion.mpr ⟨a,h,hn'⟩)
  let g (a : A) := a.val ∪ (⋃₀ A)ᶜ
  have eq (a : A) : AlmostEqual (g a) a.val := by
    refine ⟨ht.subset ?_,almostSubset_of_subset subset_union_left⟩
    exact fun _ h => h.1.resolve_left h.2
  obtain ⟨m,sz⟩ := finite_change_mad ha g eq
  refine ⟨_,m,sz,eq_univ_of_forall fun n => ?_,⟨id,Function.injective_id,?_⟩,
    ⟨id,Function.injective_id,?_⟩⟩
  · by_cases hn : n ∈ ⋃₀ A
    · obtain ⟨a,h,t⟩ := mem_sUnion.mp hn
      exact mem_sUnion.mpr ⟨_,mem_range_self (⟨a,h⟩ : A),Or.inl t⟩
    obtain ⟨a,h⟩ := ha.1.1.nonempty
    exact mem_sUnion.mpr ⟨_,mem_range_self (⟨a,h⟩ : A),Or.inr hn⟩
  · exact fun a h => ⟨_,mem_range_self (⟨a,h⟩ : A),(eq ⟨a,h⟩).2⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨a.val,a.property,(eq a).1⟩

theorem star_of_embedded_rows (ha : MAD A) (hb : MAD B) (he : Function.Injective e)
    (hr : ∀ b ∈ B, e '' b ∈ A) : KatetovStarMap A B e := by
  intro a h
  rcases (e ⁻¹' a).finite_or_infinite with t | t
  · obtain ⟨b,hb⟩ := hb.1.1.nonempty
    exact ⟨b,hb,t.subset diff_subset⟩
  obtain ⟨b,hb,m⟩ := hb.2 _ t
  have eq : a = e '' b := by
    by_contra ne
    apply m
    apply ((ha.1.2.2 a h _ (hr b hb) ne).preimage he.injOn).subset
    exact fun _ x => ⟨x.1,mem_image_of_mem _ x.2⟩
  exact ⟨b,hb,almostSubset_of_subset (by rw [eq,preimage_image_eq _ he])⟩

/-- Theorem 5.3(1), with injective witnesses and a covering lower bound. -/
theorem star_common_lower {ι : Type} (B : ι → Set (Set ℕ)) (ht : #ι ≤ 𝔠)
    (hb : ∀ i, MAD (B i)) :
    ∃ U, MAD U ∧ #U = 𝔠 ∧ ⋃₀ U = Set.univ ∧ ∀ i, InjectiveStar U (B i) := by
  obtain ⟨A,ha,sz,red⟩ := mad_common_lower_rows B ht hb
  obtain ⟨U,hu,hc,c,_,ref⟩ := star_cover ha
  refine ⟨U,hu,hc.trans sz,c,fun i => ref.trans ?_⟩
  obtain ⟨e,he,_,hr⟩ := red i
  exact ⟨e,he,star_of_embedded_rows ha (hb i) he hr⟩

/-- Use the covering convention only on the family from which an
arbitrary reverse map must be ruled out. -/
theorem star_common_strict {ι : Type} (B : ι → Set (Set ℕ)) (ht : #ι ≤ 𝔠)
    (hb : ∀ i, MAD (B i) ∧ ⋃₀ (B i) = Set.univ) :
    ∃ U, (MAD U ∧ ⋃₀ U = Set.univ) ∧ #U = 𝔠 ∧
      ∀ i, InjectiveStar U (B i) ∧ ¬ KatetovStar (B i) U := by
  obtain ⟨A,ha,_,_,g⟩ := star_common_lower B ht fun i => (hb i).1
  obtain ⟨V,hv,sz,ref,strict⟩ := mad_strict_refinement ha
  obtain ⟨U,hu,hc,c,_,r⟩ := star_cover hv
  refine ⟨U,⟨hu,c⟩,hc.trans sz,fun i =>
    ⟨(r.trans ref.injectiveStar).trans (g i),fun h => strict.2 ?_⟩⟩
  exact ((g i).katetov.trans (h.katetov (hb i).2)).trans r.katetov

/-- Theorem 5.3(2). If the starting family covers ω then even the
comparison with this original upper bound can be made strict. -/
theorem katetov_star_chain (ha : MAD A) :
    ∃ F : (Order.succ (Cardinal.continuum.{0})).ord.ToType → Set (Set ℕ),
      (∀ i, MAD (F i) ∧ ⋃₀ F i = Set.univ ∧ #(F i) = 𝔠 ∧ InjectiveStar (F i) A ∧
        (⋃₀ A = Set.univ → ¬ KatetovStar A (F i))) ∧
      ∀ i j, i < j → InjectiveStar (F j) (F i) ∧ ¬ KatetovStar (F i) (F j) := by
  have norm : ∃ B, MAD B ∧ ⋃₀ B = Set.univ ∧ InjectiveStar B A ∧ (⋃₀ A = Set.univ → B = A) := by
    by_cases d : ⋃₀ A = Set.univ
    · exact ⟨A,ha,d,RowRefines.injectiveStar (fun a h => ⟨a,h,Subset.rfl⟩),fun _ => rfl⟩
    obtain ⟨B,m,_,c,_,r⟩ := star_cover ha
    exact ⟨B,m,c,r,fun h => (d h).elim⟩
  obtain ⟨B,m,c,r,eq⟩ := norm
  obtain ⟨F,h,g⟩ := mad_lower_recursion (fun U => ⋃₀ U = Set.univ)
    (fun V W => InjectiveStar V W ∧ ¬ KatetovStar W V)
    (fun _ t e => star_common_strict _ t e) ⟨m,c⟩
  refine ⟨F,fun i => ⟨(h i).1.1,(h i).1.2,(h i).2.1,(h i).2.2.1.trans r,?_⟩,g⟩
  intro d u
  exact (h i).2.2.2 ((eq d).symm ▸ u)

/-- Convention check for Definition 5.2. Under the library's MAD
convention a finite edit can destroy transitivity of the *raw* test.
This is why the constructions compose injective witnesses instead. -/
theorem star_omission_test :
    ∃ A B C : Set (Set ℕ), MAD A ∧ MAD B ∧ MAD C ∧
      KatetovStar A B ∧ KatetovStar B C ∧ ¬ KatetovStar A C := by
  obtain ⟨U,hu,_⟩ := spectrum_max.1
  obtain ⟨A,ha,_,cv,_⟩ := star_cover hu
  let f (a : A) := a.val \ {0}
  have eq (a : A) : AlmostEqual (f a) a.val := by
    refine ⟨almostSubset_of_subset diff_subset,(finite_singleton 0).subset ?_⟩
    exact fun _ h => not_not.mp fun g => h.2 ⟨h.1,g⟩
  have hb := (finite_change_mad ha f eq).1
  obtain ⟨C,hc,_,_,st⟩ := mad_strict_refinement ha
  refine ⟨A,range f,C,ha,hb,hc,
    ⟨id,fun a h => ⟨_,mem_range_self (⟨a,h⟩ : A),(eq ⟨a,h⟩).2⟩⟩,
    star_of_omitted ?_ hc.1.1.nonempty,fun h => st.2 (h.katetov cv)⟩
  intro t
  obtain ⟨_,⟨a,rfl⟩,m⟩ := mem_sUnion.mp (t.symm ▸ mem_univ 0 : 0 ∈ ⋃₀ range f)
  exact m.2 rfl

end InfinitaryCombinatorics.MADTheory

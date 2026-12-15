import InfinitaryCombinatorics.MAD.KatetovSum

/-!
# Strict descent for MAD ideals in ZFC

Hrušák–García Ferreira, *Ordering MAD families a la Katětov*,
Proposition 2.3 and Corollary 2.4, p. 1339. Use continuum-many
independent diagonalization cells, one for each candidate reduction.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants SetIdeal

variable {A B : Set (Set ℕ)}

/-- A KB reduction one way and failure even for arbitrary maps the other. -/
def KatetovStrict (B A : Set (Set ℕ)) : Prop :=
  KatetovBlass (generatedIdeal B) (generatedIdeal A) ∧
  ¬ Katetov (generatedIdeal A) (generatedIdeal B)

namespace KatetovSum

/-- Choose a fibre so that a prescribed infinite trace forces positivity
in any AD family containing that fibre. -/
theorem thick_on {x a : Set ℕ} (h : (x ∩ a).Infinite) :
    ∃ P, MaximalOn P a ∧ #P = 𝔠 ∧ ∀ U, ADFamily U → P ⊆ U → ¬ InIdeal U x := by
  obtain ⟨E,he,eq⟩ := spectrum_on spectrum_max.1 h
  have inf : E.Infinite := Set.infinite_coe_iff.mp (aleph0_le_mk_iff.mp
    (aleph0_le_continuum.trans_eq eq.symm))
  obtain ⟨V,hv,mv⟩ := exists_mad_extension ⟨inf,he.1⟩
  let P := restrictFamily V a
  have sub : E ⊆ P := by
    intro b hb
    have ha : b ⊆ a := (he.2.1 b hb).trans inter_subset_right
    exact ⟨he.1.1 _ hb,b,hv hb,(inter_eq_right.mpr ha).symm⟩
  have upper : #P ≤ 𝔠 := by
    simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le P
  refine ⟨P,restrict_maximal mv a,le_antisymm upper (eq.ge.trans (mk_le_mk_of_subset sub)),
    fun U ad hs sm => inf ((ideal_traces_finite ad sm).subset ?_)⟩
  exact fun b hb => ⟨hs (sub hb),(he.1.1 _ hb).mono (fun _ hn => ⟨(he.2.1 _ hb hn).1,hn⟩)⟩

theorem wide (ha : MAD A) :
    ∃ E, MAD E ∧ #E = 𝔠 ∧ RowRefines E A := by
  classical
  choose! P hm eq using fun a (h : a ∈ A) => spectrum_on spectrum_max.1 (ha.1.2.1 _ h)
  obtain ⟨a,m⟩ := ha.1.1.nonempty
  have hh := refinement_mad ha hm
  have sub : P a ⊆ refinement A P := fun _ h => mem_refinement.mpr ⟨a,m,h⟩
  exact ⟨_,hh,le_antisymm (spectrum_bounds ⟨_,hh,rfl⟩).2
    ((eq a m).ge.trans (mk_le_mk_of_subset sub)),refinement_rows hm⟩

/-- Design one fibre for a given candidate. No surjectivity or
finite-to-one hypothesis is imposed on the candidate. -/
theorem diagonal (ha : MAD A) (f : ℕ → ℕ) {b : Set ℕ} (hi : b.Infinite) :
    ∃ P, MaximalOn P b ∧ ∃ s, InIdeal A s ∧
      ∀ U, ADFamily U → P ⊆ U → ¬ InIdeal U (f ⁻¹' s) := by
  obtain ⟨s,hs,h⟩ := large_pullback ha f hi
  rw [inter_comm] at h
  obtain ⟨P,hp,_,kill⟩ := thick_on h
  exact ⟨P,hp,s,hs,kill⟩

end KatetovSum

/-- Proposition 2.3. Literal refinement witnesses one direction by
the identity; the reverse fails for *all* functions. -/
theorem mad_strict_refinement (ha : MAD A) :
    ∃ B, MAD B ∧ #B = 𝔠 ∧ RowRefines B A ∧ KatetovStrict B A := by
  classical
  obtain ⟨E,he,eq,sub⟩ := KatetovSum.wide ha
  have hc : #(ℕ → ℕ) = #E := by
    rw [eq]
    simp only [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  let f := Function.extend (Subtype.val : E → Set ℕ) e.symm (fun _ _ => 0)
  have ef (b : E) : f b.val = e.symm b := Subtype.val_injective.extend_apply _ _ _
  choose! P hm hkill using fun b (h : b ∈ E) => KatetovSum.diagonal ha (f b) (he.1.2.1 _ h)
  have mad := refinement_mad he hm
  have ref := (refinement_rows hm).trans sub
  refine ⟨_,mad,le_antisymm (spectrum_bounds ⟨_,mad,rfl⟩).2
    (eq.ge.trans (refinement_card_ge he.1.2 hm)),ref,⟨id,fun _ h => h,ref.identity ha⟩,?_⟩
  rintro ⟨g,hg⟩
  obtain ⟨s,hs,kill⟩ := hkill (e g).val (e g).property
  rw [ef,Equiv.symm_apply_apply] at kill
  exact kill _ mad.1.2 (fun _ m => mem_refinement.mpr ⟨_,(e g).property,m⟩) (hg s hs)

/-- Take a common lower bound and strictly refine it. -/
theorem mad_common_strict_lower {ι : Type} (B : ι → Set (Set ℕ)) (ht : #ι ≤ 𝔠)
    (hb : ∀ i, MAD (B i)) :
    ∃ U, MAD U ∧ #U = 𝔠 ∧ ∀ i, KatetovStrict U (B i) := by
  obtain ⟨V,hv,_,le⟩ := mad_common_lower B ht hb
  obtain ⟨U,hu,eq,_,lt⟩ := mad_strict_refinement hv
  exact ⟨U,hu,eq,fun i => ⟨lt.1.trans (le i).1,fun h => lt.2 ((le i).2.katetov.trans h)⟩⟩

/-- A lower-bound construction can be iterated below a fixed family
without any assumption on the regularity of the continuum. -/
theorem mad_lower_recursion (P : Set (Set ℕ) → Prop)
    (R : Set (Set ℕ) → Set (Set ℕ) → Prop)
    (build : ∀ {ι : Type} (B : ι → Set (Set ℕ)), #ι ≤ 𝔠 → (∀ i, MAD (B i) ∧ P (B i)) →
      ∃ U, (MAD U ∧ P U) ∧ #U = 𝔠 ∧ ∀ i, R U (B i))
    (ha : MAD A ∧ P A) :
    ∃ F : (Order.succ (Cardinal.continuum.{0})).ord.ToType → Set (Set ℕ),
      (∀ i, (MAD (F i) ∧ P (F i)) ∧ #(F i) = 𝔠 ∧ R (F i) A) ∧
      ∀ i j, i < j → R (F j) (F i) := by
  classical
  let I := (Order.succ 𝔠).ord.ToType
  let Good := {B : Set (Set ℕ) // (MAD B ∧ P B) ∧ #B = 𝔠 ∧ R B A}
  have step (i : I) (v : ∀ j : I, j < i → Good) :
      ∃ B : Good, ∀ j (h : j < i), R B.val (v j h).val := by
    have hi : #(Iio i) ≤ 𝔠 := Order.lt_succ_iff.mp (lt_ord.mp (Ordinal.typein_lt_self i))
    let B : Option (Iio i) → Set (Set ℕ) := fun o => o.elim A (fun j => (v j.val j.property).val)
    have le : #(Option (Iio i)) ≤ 𝔠 := by
      rw [mk_option]
      exact (add_le_add hi (one_le_aleph0.trans aleph0_le_continuum)).trans_eq
        (add_eq_self aleph0_le_continuum)
    have good : ∀ j, MAD (B j) ∧ P (B j) := by
      rintro (_|j)
      · exact ha
      exact (v j.val j.property).property.1
    obtain ⟨V,m,e,g⟩ := build B le good
    exact ⟨⟨V,m,e,g none⟩,fun j h => g (some ⟨j,h⟩)⟩
  let F : I → Good := wellFounded_lt.fix fun i v => (step i v).choose
  refine ⟨fun i => (F i).val,fun i => (F i).property,fun i j hij => ?_⟩
  have e : F j = (step j (fun k _ => F k)).choose := WellFounded.fix_eq _ _ _
  change R (F j).val (F i).val
  rw [e]
  exact (step j (fun k _ => F k)).choose_spec i hij

/-- Corollary 2.4. There is a strictly decreasing chain of length 𝔠⁺
entirely below any given MAD family. -/
theorem mad_strict_chain (ha : MAD A) :
    ∃ F : (Order.succ (Cardinal.continuum.{0})).ord.ToType → Set (Set ℕ),
      (∀ i, MAD (F i) ∧ #(F i) = 𝔠 ∧ KatetovStrict (F i) A) ∧
      ∀ i j, i < j → KatetovStrict (F j) (F i) := by
  obtain ⟨F,h,g⟩ := mad_lower_recursion (fun _ => True) KatetovStrict (fun B ht hb => by
    obtain ⟨U,m,e,p⟩ := mad_common_strict_lower B ht fun i => (hb i).1
    exact ⟨U,⟨m,trivial⟩,e,p⟩) ⟨ha,trivial⟩
  exact ⟨F,fun i => ⟨(h i).1.1,(h i).2⟩,g⟩

end InfinitaryCombinatorics.MADTheory

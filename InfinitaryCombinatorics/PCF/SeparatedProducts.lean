import InfinitaryCombinatorics.PCF.GammaStrict

/-!
# Pairwise disagreement modulo an ideal

Abraham–Magidor, Cardinal Arithmetic, §8.1, Theorem 8.11 and
Lemma 8.12. This is the supremum version of T_D (often T⁰_D).
The coordinates can be arbitrary types, including ordinal segments.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {A : I → Type u} {J : Ideal I}
  {F G : Set (∀ i, A i)} {τ : Cardinal.{u}}

/-- Distinct members agree on a small set, not merely on a set
outside the dual filter. -/
def ProductSeparated (J : Ideal I) (F : Set (∀ i, A i)) : Prop :=
  F.Pairwise (fun f g => J.Small (fun i => f i = g i))

/-- Every element of the full product agrees with a member on a positive set. -/
def PositiveReader (J : Ideal I) (F : Set (∀ i, A i)) : Prop :=
  ∀ g : (∀ i, A i), ∃ f : F, ¬ J.Small (fun i => g i = f.val i)

/-- The disagreement number of a dependent product, with J the ideal
dual to D. No completeness or regularity is built into this definition. -/
noncomputable def disagreementNumber (J : Ideal I) (A : I → Type u) : Cardinal.{u} :=
  ⨆ F : {F : Set (∀ i, A i) // ProductSeparated J F}, #F.val

theorem ProductSeparated.le_number (h : ProductSeparated J F) :
    #F ≤ disagreementNumber J A :=
  le_ciSup (f := fun G : {G : Set (∀ i, A i) // ProductSeparated J G} => #G.val)
    Cardinal.bddAbove_of_small ⟨F,h⟩

theorem ProductSeparated.eq_of_positive (h : ProductSeparated J F) {x y : F}
    (he : ¬ J.Small (fun i => x.val i = y.val i)) : x = y :=
  Subtype.ext (by_contra fun hn => he (h x.property y.property hn))

/-- A maximal separated family is exactly a separated positive reader. -/
theorem productSeparated_maximal_iff (hj : J.IsProper) :
    Maximal (ProductSeparated J) F ↔ ProductSeparated J F ∧ PositiveReader J F := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro g
    by_contra! hn
    have hi : ProductSeparated J (insert g F) := by
      rintro x (rfl|hx) y (rfl|hy) hne
      · exact (hne rfl).elim
      · exact hn ⟨y,hy⟩
      · exact J.subset_small (hn ⟨x,hx⟩) fun _ hxy => hxy.symm
      · exact h.1 hx hy hne
    have hg : g ∈ F := h.2 hi (subset_insert _ _) (mem_insert _ _)
    exact hj (J.subset_small (hn ⟨g,hg⟩) (fun _ _ => rfl))
  · rintro ⟨h,hr⟩
    refine ⟨h,?_⟩
    intro G hG hFG g hg
    obtain ⟨f,hf⟩ := hr g
    have he : g = f.val := congrArg Subtype.val (hG.eq_of_positive (x := ⟨g,hg⟩)
      (y := ⟨f.val,hFG f.property⟩) hf)
    exact he.symm ▸ f.property

/-- A separated family extending any specified seed. -/
theorem ProductSeparated.extend (h : ProductSeparated J F) :
    ∃ G, F ⊆ G ∧ Maximal (ProductSeparated J) G := by
  refine zorn_subset_nonempty {G | ProductSeparated J G} ?_ F h
  intro c hc hchain _
  refine ⟨⋃₀ c,?_,fun s h => subset_sUnion_of_mem h⟩
  intro x hx y hy hne
  obtain ⟨s,hs,hx⟩ := mem_sUnion.mp hx
  obtain ⟨t,ht,hy⟩ := mem_sUnion.mp hy
  rcases hchain.total hs ht with hst|hts
  · exact (show ProductSeparated J t from hc ht) (hst hx) hy hne
  · exact (show ProductSeparated J s from hc hs) hx (hts hy) hne

/-- A reader bounds all separated families. Equality on the same
positive set with the same reader forces two rows to agree there. -/
theorem PositiveReader.bound (h : PositiveReader J F) :
    disagreementNumber J A ≤ #F * 2 ^ #I := by
  choose r hr using h
  refine ciSup_le' ?_
  intro G
  let code (x : G.val) : F × Set I := (r x.val,{i | x.val i = (r x.val).val i})
  have inj : Function.Injective code := by
    intro x y he
    have e : r x.val = r y.val := congrArg Prod.fst he
    apply G.property.eq_of_positive
    intro hs
    apply hr x.val
    apply J.subset_small hs
    intro i hi
    have hy : i ∈ (code y).2 := he ▸ (show i ∈ (code x).2 from hi)
    exact (show x.val i = (r x.val).val i from hi).trans
      ((congrArg (fun z : F => z.val i) e).trans (Eq.symm hy))
  simpa only [mk_prod,lift_id,mk_set] using mk_le_of_injective inj

/-- For a finite index set every positive reader already bounds
the supremum without the power-set factor. -/
theorem PositiveReader.bound_of_finite (h : PositiveReader J F) (hi : #I < ℵ₀) :
    disagreementNumber J A ≤ #F := by
  classical
  refine ciSup_le' ?_
  intro G
  by_contra! hn
  letI : Nonempty G.val := mk_ne_zero_iff.mp (zero_le.trans_lt hn).ne'
  have step (i : I) : ∃ v : A i, J.Small (fun j => j = i) ∨ ∀ f : F, v ≠ f.val i := by
    by_cases hs : J.Small (fun j => j = i)
    · exact ⟨(Classical.arbitrary G.val).val i,Or.inl hs⟩
    by_contra! hh
    choose r hr using fun g : G.val => (hh (g.val i)).2
    have inj : Function.Injective r := by
      intro x y he
      apply G.property.eq_of_positive
      intro hx
      apply hs
      apply J.subset_small hx
      rintro _ rfl
      exact (hr x).trans ((congrArg (fun z : F => z.val _) he).trans (hr y).symm)
    exact hn.not_ge (mk_le_of_injective inj)
  choose g hg using step
  obtain ⟨f,hf⟩ := h g
  let D (i : I) := {j | j = i ∧ g i = f.val i}
  have hd (i) : J.Small (· ∈ (D i)) := by
    rcases hg i with hs|hs
    · exact J.subset_small hs fun _ hx => hx.1
    · exact J.subset_small J.empty_small fun _ hx => hs f hx.2
  exact hf (J.subset_small (complete_aleph0 J hi D hd)
    (fun i he => mem_iUnion.mpr ⟨i,rfl,he⟩))

/-- Abraham–Magidor 8.11. This includes singular values of the number. -/
theorem maximal_size_of_power_lt (hj : J.IsProper) (h : Maximal (ProductSeparated J) F)
    (ht : 2 ^ #I < disagreementNumber J A) : #F = disagreementNumber J A := by
  obtain ⟨hs,hr⟩ := (productSeparated_maximal_iff hj).mp h
  refine le_antisymm hs.le_number ?_
  rcases lt_or_ge #I ℵ₀ with hi|hi
  · exact hr.bound_of_finite hi
  have hu := hi.trans (cantor #I).le
  have hb : disagreementNumber J A ≤ max #F (2 ^ #I) := by
    refine hr.bound.trans ?_
    have hm := hu.trans (le_max_right #F (2 ^ #I))
    simpa only [mul_eq_max hm hm,max_self] using mul_le_mul'
      (le_max_left #F (2 ^ #I)) (le_max_right #F (2 ^ #I))
  exact (le_max_iff.mp hb).resolve_right ht.not_ge

/-- The supremum is attained, and the same witness reads the full product. -/
theorem separated_realization (hj : J.IsProper) (ht : 2 ^ #I < disagreementNumber J A) :
    ∃ F : Set (∀ i, A i), #F = disagreementNumber J A ∧ ProductSeparated J F ∧
      PositiveReader J F := by
  obtain ⟨F,_,hF⟩ := (show ProductSeparated J (∅ : Set (∀ i, A i)) from
    fun _ hx => (notMem_empty _ hx).elim).extend
  exact ⟨F,maximal_size_of_power_lt hj hF ht,(productSeparated_maximal_iff hj).mp hF⟩

/-- Indexed lower bounds need no separate injectivity argument. -/
theorem le_disagreementNumber {X : Type u} (hj : J.IsProper) (f : X → ∀ i, A i)
    (h : ∀ x y, x ≠ y → J.Small (fun i => f x i = f y i)) :
    #X ≤ disagreementNumber J A := by
  have inj : Function.Injective f := by
    intro x y hxy
    by_contra hn
    exact hj (J.subset_small (h x y hn) (fun i _ => congrFun hxy i))
  have hs : ProductSeparated J (range f) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hne
    exact h x y (ne_of_apply_ne _ hne)
  exact (mk_range_eq _ inj).symm.trans_le hs.le_number

/-- Strict chains off J-small sets give the lower bound, also for
ordinal segments not known to be regular initial ordinals. -/
theorem chain_le_disagreementNumber {X : Type u} [LinearOrder X]
    [∀ i, PartialOrder (A i)] (hj : J.IsProper) (f : X → ∀ i, A i)
    (h : ∀ x y, x < y → J.Eventually fun i => f x i < f y i) :
    #X ≤ disagreementNumber J A := by
  apply le_disagreementNumber hj f
  intro x y hne
  rcases hne.lt_or_gt with hlt|hgt
  · exact J.subset_small (h x y hlt) (fun _ he h' => h'.ne he)
  · exact J.subset_small (h y x hgt) (fun _ he h' => h'.ne he.symm)

/-- Abraham–Magidor 8.12 on the native PCF frame. Convert the given
quotient scale to pointwise strictness modulo J first. -/
theorem tcf_le_disagreementNumber {a : I → Cardinal.{u}} (hr : ∀ i, (a i).IsRegular)
    (hj : J.IsProper) (ht : τ.IsRegular)
    (h : HasTrueCofinality (frame a J) (length τ)) :
    τ ≤ disagreementNumber J (fun i => Point (a i)) := by
  obtain ⟨s⟩ := strict_scale_of_tcf hr h ht
  apply (mk_ord_toType τ).symm.trans_le
  apply chain_le_disagreementNumber hj (show Point τ → Section a from s.seq)
  intro x y hxy
  exact J.eventually_mono (s.increasing hxy) fun _ hi => lt_of_not_ge hi.2

end InfinitaryCombinatorics.PCF

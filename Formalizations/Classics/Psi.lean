import InfinitaryCombinatorics.MAD.Psi

/-! The Isbell–Mrówka space. We use the open-family characterization
of pseudocompactness: every sequence of nonempty open sets has a point
whose every neighbourhood meets infinitely many terms. -/
namespace InfinitaryCombinatorics.Formalizations.Classics.Psi
open Set
variable {A : Set (Set ℕ)}

abbrev Space (A : Set (Set ℕ)) := ℕ ⊕ A

def Open (U : Set (Space A)) : Prop :=
  ∀ a : A, Sum.inr a ∈ U → {n ∈ a.val | Sum.inl n ∉ U}.Finite

theorem tbe_open_iff (U : Set (Space A)) :
    TBE.PsiSpace.Open (TBE.PsiSpace.sumEquiv A ⁻¹' U) ↔ Open U := Iff.rfl

def Cluster (U : ℕ → Set (Space A)) (p : Space A) : Prop :=
  ∀ V, Open V → p ∈ V → {i | (U i ∩ V).Nonempty}.Infinite

def Pseudocompact (A : Set (Set ℕ)) : Prop :=
  ∀ U : ℕ → Set (Space A), (∀ i, Open (U i)) → (∀ i, (U i).Nonempty) → ∃ p, Cluster U p

theorem isolated (n : ℕ) : Open ({Sum.inl n} : Set (Space A)) :=
  fun a h => by cases (show Sum.inr a = Sum.inl n from h)

theorem dense (ha : ADFamily A) {U : Set (Space A)} (ho : Open U) (hu : U.Nonempty) :
    ∃ n, Sum.inl n ∈ U := by
  obtain ⟨n | a, h⟩ := hu
  · exact ⟨n, h⟩
  · by_contra! hn
    exact ha.1 _ a.property ((ho a h).subset fun n hm => ⟨hm, hn n⟩)

theorem mad_pseudocompact (h : MAD A) : Pseudocompact A := by
  intro U ho hu
  choose x hx using fun i => dense h.1.2 (ho i) (hu i)
  by_cases hr : (range x).Infinite
  · obtain ⟨a, ha, hi⟩ := h.2 _ hr
    refine ⟨Sum.inr ⟨a, ha⟩, fun V hv hm hf => ?_⟩
    apply hi
    apply ((hf.image x).union (hv ⟨a, ha⟩ hm)).subset
    rintro _ ⟨⟨i,rfl⟩, hai⟩
    by_cases hh : Sum.inl (x i) ∈ V
    · exact Or.inl ⟨i, ⟨_, hx i, hh⟩, rfl⟩
    · exact Or.inr ⟨hai,hh⟩
  · have hex : ∃ n ∈ range x, {i | x i = n}.Infinite := by
      by_contra hn
      have hf : ∀ n ∈ range x, ¬ {i | x i = n}.Infinite := fun n hm hi => hn ⟨n, hm, hi⟩
      apply (infinite_univ : (univ : Set ℕ).Infinite)
      apply ((not_infinite.mp hr).biUnion (fun n hm => not_infinite.mp (hf n hm))).subset
      exact fun i _ => mem_iUnion₂.mpr ⟨x i, mem_range_self _, rfl⟩
    obtain ⟨n, _, hn⟩ := hex
    exact ⟨Sum.inl n, fun V _ hm => hn.mono fun i hi =>
      ⟨Sum.inl (x i), hx i, by rwa [show x i = n from hi]⟩⟩

/-- An infinite set orthogonal to the family gives a locally finite
sequence of isolated open points. -/
theorem mad_iff_pseudocompact (ha : R0.AlmostDisjoint A) :
    MAD A ↔ Pseudocompact A := by
  refine ⟨mad_pseudocompact, fun h => ⟨ha, ?_⟩⟩
  intro s hs
  let e : ℕ ↪ s := hs.natEmbedding s
  let x (n : ℕ) := (e n).val
  have hx : Function.Injective x := fun _ _ he => e.injective (Subtype.ext he)
  let U : ℕ → Set (Space A) := fun i => {Sum.inl (x i)}
  obtain ⟨n | a, hp⟩ := h U (fun i => isolated _) (fun i => singleton_nonempty _)
  · exfalso
    apply hp _ (isolated n) rfl
    apply ((finite_singleton n).preimage hx.injOn).subset
    rintro i ⟨y, hy, hy'⟩
    exact Sum.inl.inj ((show y = Sum.inl (x i) from hy).symm.trans hy')
  · refine ⟨a.val, a.property, fun hf => ?_⟩
    let V : Set (Space A) := insert (Sum.inr a) (Sum.inl '' a.val)
    have hv : Open V := by
      rintro b (he | ⟨_,_,he⟩)
      · have : b = a := Sum.inr.inj he
        subst b
        exact finite_empty.subset fun n hn => (hn.2 (Or.inr ⟨n, hn.1, rfl⟩)).elim
      · cases he
    apply hp V hv (Or.inl rfl)
    apply (hf.preimage hx.injOn).subset
    rintro i ⟨y, hy, hm⟩
    rw [show y = Sum.inl (x i) from hy] at hm
    rcases hm with he | ⟨m,hma,he⟩
    · cases he
    · exact ⟨(e i).property, (Sum.inl.inj he) ▸ hma⟩

/-- The open-family criterion on the actual topology, including repeated terms. -/
theorem mad_iff_open_cluster (ha : R0.AlmostDisjoint A) :
    MAD A ↔ ∀ U : ℕ → Set (TBE.PsiSpace A), (∀ i, IsOpen (U i)) →
      (∀ i, (U i).Nonempty) → ∃ p, ∀ V, IsOpen V → p ∈ V →
        {i | (U i ∩ V).Nonempty}.Infinite := by
  rw [mad_iff_pseudocompact ha]
  let e := TBE.PsiSpace.sumEquiv A
  have left (V : Set (TBE.PsiSpace A)) : Open (e.symm ⁻¹' V) ↔ IsOpen V := Iff.rfl
  have right (V : Set (Space A)) : IsOpen (e ⁻¹' V) ↔ Open V := Iff.rfl
  constructor
  · intro h U ho hn
    obtain ⟨p,hp⟩ := h (fun i => e.symm ⁻¹' U i) (fun i => (left _).2 (ho i))
      (fun i => e.symm.surjective.nonempty_preimage.2 (hn i))
    refine ⟨e.symm p,fun V hv hm => ?_⟩
    simpa only [← preimage_inter, e.symm.surjective.nonempty_preimage] using
      hp (e.symm ⁻¹' V) ((left _).2 hv) hm
  · intro h U ho hn
    obtain ⟨p,hp⟩ := h (fun i => e ⁻¹' U i) (fun i => (right _).2 (ho i))
      (fun i => e.surjective.nonempty_preimage.2 (hn i))
    refine ⟨e p,fun V hv hm => ?_⟩
    simpa only [← preimage_inter, e.surjective.nonempty_preimage] using
      hp (e ⁻¹' V) ((right _).2 hv) hm

end InfinitaryCombinatorics.Formalizations.Classics.Psi

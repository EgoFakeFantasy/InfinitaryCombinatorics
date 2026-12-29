import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.Zorn
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Lattice

/-! Ordinary AD/MAD families and their actual generated ideals. -/
namespace PullbackSpectrumMAD

open Set Cardinal
universe u

def AD {X : Type u} (A : Set (Set X)) : Prop :=
  (∀ a ∈ A, a.Infinite) ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a ∩ b).Finite

def MaxAD {X : Type u} (A : Set (Set X)) : Prop :=
  AD A ∧ ∀ s : Set X, s.Infinite → ∃ a ∈ A, (s ∩ a).Infinite

def MAD {X : Type u} (A : Set (Set X)) : Prop :=
  A.Infinite ∧ MaxAD A

def AlmostSubset {X : Type u} (s t : Set X) : Prop := (s \ t).Finite

def AlmostEq {X : Type u} (s t : Set X) : Prop := AlmostSubset s t ∧ AlmostSubset t s

def Orthogonal {X : Type u} (A : Set (Set X)) (s : Set X) : Prop :=
  ∀ a ∈ A, (s ∩ a).Finite

def InIdeal {X : Type u} (D : Set (Set X)) (s : Set X) : Prop :=
  ∃ F : Finset (Set X), (∀ a ∈ F, a ∈ D) ∧
    AlmostSubset s (⋃ a ∈ F, a)

theorem finiteInter_of_almost {X : Type u} {s a b : Set X}
    (h : AlmostSubset s a) (h' : (a ∩ b).Finite) : (s ∩ b).Finite := by
  exact (h.union h').subset (fun x hx => by
    by_cases hxa : x ∈ a
    · exact Or.inr ⟨hxa,hx.2⟩
    · exact Or.inl ⟨hx.1,hxa⟩)

theorem almost_trans {X : Type u} {s a b : Set X}
    (h : AlmostSubset s a) (h' : AlmostSubset a b) : AlmostSubset s b := by
  exact (h.union h').subset (fun x hx => by
    by_cases hxa : x ∈ a
    · exact Or.inr ⟨hxa,hx.2⟩
    · exact Or.inl ⟨hx.1,hxa⟩)

theorem almost_mono {X : Type u} {s a b : Set X} (h : AlmostSubset s a)
    (h' : a ⊆ b) : AlmostSubset s b :=
  h.subset fun _ hx => ⟨hx.1, fun hxa => hx.2 (h' hxa)⟩

theorem subset_almost {X : Type u} {s t : Set X} (h : s ⊆ t) : AlmostSubset s t :=
  finite_empty.subset fun _ hx => (hx.2 (h hx.1)).elim

theorem infinite_almost {X : Type u} {s t : Set X}
    (hs : s.Infinite) (h : AlmostSubset s t) : (s ∩ t).Infinite := by
  apply (hs.sdiff h).mono
  intro x hx
  exact ⟨hx.1, Classical.byContradiction fun hn => hx.2 ⟨hx.1,hn⟩⟩

theorem unique_support {X : Type u} {A : Set (Set X)} (hA : AD A)
    {s a b : Set X} (hs : s.Infinite) (ha : a ∈ A) (hb : b ∈ A)
    (hla : AlmostSubset s a) (hlb : AlmostSubset s b) : a = b := by
  by_contra hne
  exact (infinite_almost hs hlb) (finiteInter_of_almost hla (hA.2 a ha b hb hne))

theorem support_ideal_iff {X : Type u} {A D : Set (Set X)} (hA : AD A)
    (hD : D ⊆ A) {s a : Set X} (hs : s.Infinite) (ha : a ∈ A)
    (h : AlmostSubset s a) : InIdeal D s ↔ a ∈ D := by
  classical
  constructor
  · rintro ⟨F,hF,hU⟩
    by_contra hnot
    have hfin : (s ∩ ⋃ b ∈ F, b).Finite := by
      rw [inter_iUnion₂]
      exact F.finite_toSet.biUnion fun b hb =>
        finiteInter_of_almost h (hA.2 a ha b (hD (hF b hb))
          fun e => hnot (e.symm ▸ hF b hb))
    exact (infinite_almost hs hU) hfin
  · intro haD
    refine ⟨{a}, ?_, ?_⟩
    · simpa using haD
    · simpa using h

structure SelfReduction {X : Type u} (A : Set (Set X)) where
  f : ℕ → X → X
  injective : ∀ n, Function.Injective (f n)
  π : ℕ → A → A
  infinite : ∀ n (a : A), ((f n) ⁻¹' a.val).Infinite
  contained : ∀ n (a : A), AlmostSubset ((f n) ⁻¹' a.val) (π n a).val

def AllHits {X : Type u} {A : Set (Set X)} (r : SelfReduction A) (D : Set A) : Set A :=
  {a | ∀ n, r.π n a ∈ D}

def InfiniteHits {X : Type u} {A : Set (Set X)} (r : SelfReduction A) (D : Set A) : Set A :=
  {a | {n | r.π n a ∈ D}.Infinite}

theorem selfReduction_ideal_iff {X : Type u} {A : Set (Set X)} (hA : AD A)
    (r : SelfReduction A) (D : Set A) (n : ℕ) (a : A) :
    InIdeal (Subtype.val '' D) (r.f n ⁻¹' a.val) ↔ r.π n a ∈ D := by
  rw [support_ideal_iff hA (fun _ h => by obtain ⟨b,_,rfl⟩ := h; exact b.property)
    (r.infinite n a) (r.π n a).property (r.contained n a)]
  simpa only [Set.mem_image, Subtype.val_inj] using
    (show (∃ b ∈ D, b = r.π n a) ↔ r.π n a ∈ D by simp)

theorem allHits_subset_infiniteHits {X : Type u} {A : Set (Set X)}
    (r : SelfReduction A) (D : Set A) : AllHits r D ⊆ InfiniteHits r D := by
  intro a h
  exact infinite_univ.mono (fun n _ => h n)

theorem AD.mono {X : Type u} {A B : Set (Set X)} (h : AD A) (h' : B ⊆ A) : AD B :=
  ⟨fun a ha => h.1 a (h' ha), fun a ha b hb e => h.2 a (h' ha) b (h' hb) e⟩

theorem AD.insert {X : Type u} {A : Set (Set X)} (h : AD A)
    {s : Set X} (hs : s.Infinite) (ho : Orthogonal A s) : AD (insert s A) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases ha with rfl | ha
    · exact hs
    · exact h.1 a ha
  · intro a ha b hb hn
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact (hn rfl).elim
      · exact ho b hb
    · rcases hb with rfl | hb
      · rw [inter_comm]; exact ho a ha
      · exact h.2 a ha b hb hn

/-- Restricted Zorn completion: any orthogonal infinite test admits an
allowed infinite subset. -/
theorem restrictedCompletion {X : Type u} {A P : Set (Set X)}
    (hA : AD A) (hAP : A ⊆ P)
    (thin : ∀ s : Set X, s.Infinite → ∀ B, A ⊆ B → AD B → B ⊆ P →
      Orthogonal B s → ∃ t ∈ P, t.Infinite ∧ t ⊆ s) :
    ∃ B, A ⊆ B ∧ B ⊆ P ∧ MaxAD B := by
  classical
  let C : Set (Set (Set X)) := {B | A ⊆ B ∧ B ⊆ P ∧ AD B}
  have start : A ∈ C := ⟨Subset.rfl,hAP,hA⟩
  obtain ⟨B,hAB,hmax⟩ := zorn_subset_nonempty C (by
    intro c hc hchain hcne
    refine ⟨⋃₀ c, ?_, ?_⟩
    · obtain ⟨B,hB⟩ := hcne
      refine ⟨(hc hB).1.trans (subset_sUnion_of_mem hB), ?_, ?_⟩
      · intro a ha
        obtain ⟨K,hK,ha⟩ := mem_sUnion.mp ha
        exact (hc hK).2.1 ha
      · refine ⟨?_, ?_⟩
        · intro a ha
          obtain ⟨K,hK,ha⟩ := mem_sUnion.mp ha
          exact (hc hK).2.2.1 a ha
        · intro a ha b hb hn
          obtain ⟨K,hK,ha⟩ := mem_sUnion.mp ha
          obtain ⟨L,hL,hb⟩ := mem_sUnion.mp hb
          rcases hchain.total hK hL with h | h
          · exact (hc hL).2.2.2 a (h ha) b hb hn
          · exact (hc hK).2.2.2 a ha b (h hb) hn
    · exact fun _ h => subset_sUnion_of_mem h) A start
  have hB : B ∈ C := hmax.prop
  refine ⟨B,hAB,hB.2.1,hB.2.2,?_⟩
  intro s hs
  by_contra! h
  have ho : Orthogonal B s := fun a ha => h a ha
  obtain ⟨t,htP,hti,hts⟩ := thin s hs B hAB hB.2.2 hB.2.1 ho
  have hot : Orthogonal B t := fun a ha => (ho a ha).subset (inter_subset_inter_left _ hts)
  have hIns : insert t B ∈ C := ⟨hAB.trans (subset_insert _ _),
    insert_subset htP hB.2.1, hB.2.2.insert hti hot⟩
  have ht : t ∈ B := hmax.eq_of_le hIns (subset_insert _ _) ▸ (mem_insert t B)
  exact hti (by simpa using hot t ht)

theorem adCompletion {X : Type u} {A : Set (Set X)} (hA : AD A) :
    ∃ B, A ⊆ B ∧ MaxAD B := by
  obtain ⟨B,hB,_,hm⟩ := restrictedCompletion hA (subset_univ A)
    (fun s hs _ _ _ _ _ => ⟨s,mem_univ _,hs,Subset.rfl⟩)
  exact ⟨B,hB,hm⟩

theorem SelfReduction.onto {X : Type u} {A : Set (Set X)} (hA : MaxAD A)
    (r : SelfReduction A) (n : ℕ) : Function.Surjective (r.π n) := by
  intro b
  obtain ⟨a,ha,hi⟩ := hA.2 (r.f n '' b.val)
    ((hA.1.1 _ b.property).image (r.injective n).injOn)
  have hinf : ((r.f n ⁻¹' a) ∩ b.val).Infinite := by
    intro hf
    apply hi
    refine (hf.image (r.f n)).subset ?_
    rintro x ⟨⟨y,hy,rfl⟩,hx⟩
    exact ⟨y,⟨hx,hy⟩,rfl⟩
  refine ⟨⟨a,ha⟩,Subtype.ext ?_⟩
  by_contra hn
  exact hinf (finiteInter_of_almost (r.contained n ⟨a,ha⟩)
    (hA.1.2 _ (r.π n ⟨a,ha⟩).property _ b.property hn))

end PullbackSpectrumMAD

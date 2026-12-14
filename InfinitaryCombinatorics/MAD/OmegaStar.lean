import InfinitaryCombinatorics.MAD.UltraPseudo
import InfinitaryCombinatorics.Invariants.Tower
import Mathlib.Topology.Compactification.StoneCech

/-!
# The Novák number of ω* and forcing axioms on infinite subsets of ω

The topology is mathlib's ultrafilter topology restricted to free
ultrafilters. The dense sets in the forcing axiom need not be open or
closed under refinements. A filter is nonempty, upward closed modulo
finite, directed modulo finite, and contains only infinite sets.

Guzmán–Hrušák–Rodrigues–Todorčević–Tomita, arXiv:2004.08760v1,
Theorem 2.4 (a) ↔ (d), with the index type allowed to vary.
-/

namespace InfinitaryCombinatorics
open Set Cardinal Topology Filter Invariants

/-- A dense set of conditions in ([ω]^ω, ⊆*). -/
def ModFinDense (D : Set (Set ℕ)) : Prop :=
  (∀ B ∈ D, B.Infinite) ∧ ∀ A : Set ℕ, A.Infinite → ∃ B ∈ D, AlmostSubset B A

theorem Invariants.DenseOpen.modFinDense {D} (h : DenseOpen D) : ModFinDense D := by
  refine ⟨h.1,fun A ha => ?_⟩
  obtain ⟨B,hb,hs⟩ := h.2.2 A ha
  exact ⟨B,hb,almostSubset_of_subset hs⟩

/-- A filter in the preorder of infinite sets modulo finite. -/
def ModFinFilter (G : Set (Set ℕ)) : Prop :=
  G.Nonempty ∧ (∀ A ∈ G, A.Infinite) ∧
  (∀ A ∈ G, ∀ B, AlmostSubset A B → B ∈ G) ∧
  ∀ A ∈ G, ∀ B ∈ G, ∃ C ∈ G, AlmostSubset C A ∧ AlmostSubset C B

/-- FA indexed by ι. Using repetitions allows families of size at most #ι. -/
def ModFinFA (ι : Type*) : Prop :=
  ∀ D : ι → Set (Set ℕ), (∀ i, ModFinDense (D i)) →
    ∃ G, ModFinFilter G ∧ ∀ i, ∃ A ∈ D i, A ∈ G

namespace FreeUltra

/-- The clopen A* on the ultrafilter remainder. -/
def shadow (A : Set ℕ) : Set FreeUltra := {p | A ∈ p.val}

variable {A B : Set ℕ} {p : FreeUltra}

theorem clopen (A : Set ℕ) : IsClopen (shadow A) :=
  ⟨(ultrafilter_isClosed_basic A).preimage continuous_subtype_val,
    (ultrafilter_isOpen_basic A).preimage continuous_subtype_val⟩

theorem local_basis {U : Set FreeUltra} (ho : IsOpen U) (hp : p ∈ U) :
    ∃ A, p ∈ shadow A ∧ shadow A ⊆ U := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨_,⟨A,rfl⟩,ha,hb⟩ :=
    ultrafilterBasis_is_basis.exists_subset_of_mem_open (show p.val ∈ V from hp) hV
  exact ⟨A,ha,fun q hq => hb (show q.val ∈ {u | A ∈ u} from hq)⟩

theorem infinite (h : A ∈ p.val) : A.Infinite := by
  intro hf
  obtain ⟨_,hm,hn⟩ := ((show ∀ᶠ n in (p.val : Filter ℕ), n ∈ A from h).and
    (hf.eventually_cofinite_notMem.filter_mono (p.property.trans Nat.cofinite_eq_atTop.ge))).exists
  exact hn hm

theorem nonempty_iff : (shadow A).Nonempty ↔ A.Infinite := by
  constructor
  · rintro ⟨q,hq⟩
    exact infinite (p := q) hq
  · intro h
    haveI := h.cofinite_inf_principal_neBot
    let q := Ultrafilter.of (cofinite ⊓ 𝓟 A)
    have hq : (q : Filter ℕ) ≤ cofinite ⊓ 𝓟 A := Ultrafilter.of_le _
    exact ⟨⟨q, (hq.trans inf_le_left).trans Nat.cofinite_eq_atTop.le⟩,
      le_principal_iff.mp (hq.trans inf_le_right)⟩

theorem shadow_subset : shadow A ⊆ shadow B ↔ AlmostSubset A B := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨q,hq⟩ := nonempty_iff.mpr (show (A \ B).Infinite from hn)
    have ha : q ∈ shadow A := mem_of_superset (show A \ B ∈ q.val from hq) diff_subset
    have hb : Bᶜ ∈ q.val :=
      mem_of_superset (show A \ B ∈ q.val from hq) (fun _ hx => hx.2)
    exact Ultrafilter.compl_mem_iff_notMem.mp hb (h ha)
  · intro h q hq
    have he := (show (A \ B).Finite from h).eventually_cofinite_notMem.filter_mono
      (q.property.trans Nat.cofinite_eq_atTop.ge)
    exact ((show ∀ᶠ n in (q.val : Filter ℕ), n ∈ A from hq).and he).mono
      fun _ hn => by by_contra hno; exact hn.2 ⟨hn.1,hno⟩

theorem modFinFilter (p : FreeUltra) : ModFinFilter {A | A ∈ p.val} :=
  ⟨⟨Set.univ,univ_mem⟩,fun _ h => infinite (p := p) h,
    fun _ ha _ hab => shadow_subset.mpr hab (show p ∈ shadow _ from ha),
    fun A ha B hb => ⟨A ∩ B,inter_mem (show A ∈ p.val from ha) (show B ∈ p.val from hb),
      almostSubset_of_subset inter_subset_left,almostSubset_of_subset inter_subset_right⟩⟩

theorem dense_compl_singleton (p : FreeUltra) : Dense ({p}ᶜ : Set FreeUltra) := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨q,hq⟩
  obtain ⟨A,ha,hsub⟩ := local_basis ho hq
  obtain ⟨S,hs⟩ := exists_simultaneous_splitter (fun _ => A) (fun _ => infinite (p := q) ha)
  obtain ⟨p₀,h₀⟩ := nonempty_iff.mpr (hs 0).1
  obtain ⟨p₁,h₁⟩ := nonempty_iff.mpr (hs 0).2
  by_cases he : p₀ = p
  · refine ⟨p₁,hsub (shadow_subset.mpr (almostSubset_of_subset diff_subset) h₁),?_⟩
    intro h
    have hp : p₀ = p₁ := he.trans (mem_singleton_iff.mp h).symm
    have ht : S ∈ p₀.val := mem_of_superset (show A ∩ S ∈ p₀.val from h₀) inter_subset_right
    have hf : Sᶜ ∈ p₁.val := mem_of_superset (show A \ S ∈ p₁.val from h₁) (fun _ e => e.2)
    exact (Ultrafilter.compl_mem_iff_notMem.mp hf) (hp ▸ ht)
  · exact ⟨p₀,hsub (shadow_subset.mpr (almostSubset_of_subset inter_subset_left) h₀),he⟩

end FreeUltra

theorem ModFinFilter.extension {G : Set (Set ℕ)} (h : ModFinFilter G) :
    ∃ p : FreeUltra, ∀ A ∈ G, A ∈ p.val := by
  obtain ⟨A,ha⟩ := h.1
  have hu : Set.univ ∈ G := h.2.2.1 _ ha _ (almostSubset_of_subset (subset_univ _))
  let F : Filter ℕ := {
    sets := G
    univ_sets := hu
    sets_of_superset := fun hs ht => h.2.2.1 _ hs _ (almostSubset_of_subset ht)
    inter_sets := by
      intro X Y hx hy
      obtain ⟨Z,hz,hx',hy'⟩ := h.2.2.2 _ hx _ hy
      apply h.2.2.1 _ hz
      exact ((show (Z \ X).Finite from hx').union hy').subset
        (fun m he => by
          by_cases h' : m ∈ X
          · exact Or.inr ⟨he.1,fun hh => he.2 ⟨h',hh⟩⟩
          · exact Or.inl ⟨he.1,h'⟩) }
  haveI : F.NeBot := by
    rw [neBot_iff, Ne, ← empty_mem_iff_bot]
    exact fun he => h.2.1 _ he finite_empty
  have ht : F ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    intro B hb
    exact h.2.2.1 _ hu B ((mem_cofinite.mp hb).subset (fun _ he => he.2))
  exact ⟨⟨Ultrafilter.of F,(Ultrafilter.of_le F).trans ht⟩,fun _ hh => Ultrafilter.of_le F hh⟩

theorem modFinFA_iff_ultra {ι : Type*} :
    ModFinFA ι ↔ ∀ D : ι → Set (Set ℕ), (∀ i, ModFinDense (D i)) →
      ∃ p : FreeUltra, ∀ i, ∃ A ∈ D i, A ∈ p.val := by
  constructor
  · intro h D hd
    obtain ⟨G,hg,hh⟩ := h D hd
    obtain ⟨p,hp⟩ := hg.extension
    refine ⟨p,fun i => ?_⟩
    obtain ⟨A,ha,he⟩ := hh i
    exact ⟨A,ha,hp _ he⟩
  · intro h D hd
    obtain ⟨p,hp⟩ := h D hd
    exact ⟨_,p.modFinFilter,hp⟩

/-- A family of open dense subsets of ω* with empty intersection. -/
def NovakWitness (F : Set (Set FreeUltra)) : Prop :=
  (∀ U ∈ F, IsOpen U ∧ Dense U) ∧ ¬ ∃ p, ∀ U ∈ F, p ∈ U

/-- n(ω*), equivalently the least size of a cover by nowhere dense sets. -/
noncomputable def novakOmegaStar : Cardinal := minimumSize NovakWitness

theorem novakOmegaStar_attained :
    ∃ F, NovakWitness F ∧ #F = novakOmegaStar := by
  apply minimumSize_attained
  refine ⟨range fun p : FreeUltra => ({p}ᶜ : Set FreeUltra),?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨isClosed_singleton.isOpen_compl,p.dense_compl_singleton⟩
  · rintro ⟨p,hp⟩
    exact hp _ (mem_range_self p) rfl

theorem lt_novakOmegaStar_iff {ι : Type} :
    #ι < novakOmegaStar ↔ ∀ U : ι → Set FreeUltra, (∀ i, IsOpen (U i) ∧ Dense (U i)) →
      ∃ p, ∀ i, p ∈ U i := by
  constructor
  · intro h U hu
    by_contra hn
    have hw : NovakWitness (range U) :=
      ⟨forall_mem_range.mpr hu,fun ⟨p,hp⟩ => hn ⟨p,fun i => hp _ (mem_range_self i)⟩⟩
    exact h.not_ge ((minimumSize_le hw).trans mk_range_le)
  · intro h
    by_contra! hn
    obtain ⟨F,hf,he⟩ := novakOmegaStar_attained
    obtain ⟨e⟩ := (show Nonempty (F ↪ ι) from he.le.trans hn)
    let U : ι → Set FreeUltra := Function.extend e Subtype.val (fun _ => Set.univ)
    have ht (a : F) : U (e a) = a.val := e.injective.extend_apply _ _ _
    have hu (i : ι) : IsOpen (U i) ∧ Dense (U i) := by
      by_cases hi : i ∈ range e
      · obtain ⟨a,rfl⟩ := hi
        rw [ht]; exact hf.1 _ a.property
      · rw [show U i = Set.univ from Function.extend_apply' _ _ _ hi]
        exact ⟨isOpen_univ,dense_univ⟩
    obtain ⟨p,hp⟩ := h U hu
    refine hf.2 ⟨p,fun A ha => ?_⟩
    have he' := hp (e ⟨A,ha⟩)
    rw [ht] at he'
    exact he'

/-- The exact open-dense threshold for arbitrary (possibly not open)
dense requirements of the forcing preorder. -/
theorem modFinFA_iff_lt_novak {ι : Type} :
    ModFinFA ι ↔ #ι < novakOmegaStar := by
  rw [modFinFA_iff_ultra,lt_novakOmegaStar_iff]
  constructor
  · intro h U hu
    let D (i : ι) := {A : Set ℕ | A.Infinite ∧ FreeUltra.shadow A ⊆ U i}
    have hd (i : ι) : ModFinDense (D i) := by
      refine ⟨fun _ ha => ha.1,fun A ha => ?_⟩
      obtain ⟨p,hp,hq⟩ := dense_iff_inter_open.mp (hu i).2 _ (FreeUltra.clopen A).2
        (FreeUltra.nonempty_iff.mpr ha)
      obtain ⟨B,hb,hb'⟩ := FreeUltra.local_basis ((FreeUltra.clopen A).2.inter (hu i).1)
        (show p ∈ FreeUltra.shadow A ∩ U i from ⟨hp,hq⟩)
      exact ⟨B,⟨FreeUltra.infinite (p := p) hb,hb'.trans inter_subset_right⟩,
        FreeUltra.shadow_subset.mp (hb'.trans inter_subset_left)⟩
    obtain ⟨p,hp⟩ := h D hd
    refine ⟨p,fun i => ?_⟩
    obtain ⟨A,ha,he⟩ := hp i
    exact ha.2 he
  · intro h D hd
    let U (i : ι) := ⋃ A ∈ D i, FreeUltra.shadow A
    have hu (i : ι) : IsOpen (U i) ∧ Dense (U i) := by
      refine ⟨isOpen_iUnion fun _ => isOpen_iUnion fun _ => (FreeUltra.clopen _).2,
        dense_iff_inter_open.mpr ?_⟩
      rintro V hv ⟨p,hp⟩
      obtain ⟨A,ha,hs⟩ := FreeUltra.local_basis hv hp
      obtain ⟨B,hb,he⟩ := (hd i).2 A (FreeUltra.infinite (p := p) ha)
      obtain ⟨q,hq⟩ := FreeUltra.nonempty_iff.mpr ((hd i).1 _ hb)
      exact ⟨q,hs (FreeUltra.shadow_subset.mpr he hq),mem_iUnion₂.mpr ⟨B,hb,hq⟩⟩
    obtain ⟨p,hp⟩ := h U hu
    refine ⟨p,fun i => ?_⟩
    obtain ⟨B,hb,hq⟩ := mem_iUnion₂.mp (hp i)
    exact ⟨B,hb,hq⟩

end InfinitaryCombinatorics

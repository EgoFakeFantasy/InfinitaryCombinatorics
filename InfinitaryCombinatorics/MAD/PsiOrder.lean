import InfinitaryCombinatorics.MAD.KatetovStarAntichain
import InfinitaryCombinatorics.MAD.Psi

/-!
# Topological comparison of MAD families

Hrušák–García Ferreira, *Ordering MAD families a la Katětov*,
Definition 5.2, p. 1349. Use actual continuous surjections on Ψ-spaces.
Picking one isolated preimage of every natural gives an injective
single-row reduction in the reverse direction on the carriers.
-/
namespace InfinitaryCombinatorics.TBE.PsiSpace
open MADTheory SetIdeal Invariants Set Cardinal

variable {A B C : Set (Set ℕ)}

/-- The order of continuous images. -/
def PsiBelow (A B : Set (Set ℕ)) : Prop :=
  ∃ F : PsiSpace A → PsiSpace B, Continuous F ∧ Function.Surjective F

theorem PsiBelow.refl (A) : PsiBelow A A := ⟨id,continuous_id,Function.surjective_id⟩

theorem PsiBelow.trans (h : PsiBelow A B) (g : PsiBelow B C) : PsiBelow A C := by
  obtain ⟨F,hf,p⟩ := h
  obtain ⟨G,hg,q⟩ := g
  exact ⟨G ∘ F,hg.comp hf,q.comp p⟩

/-- For any continuous map onto the isolated points, a section on ω
is a single-row witness; a row mapped to an isolated point contributes
only a finite preimage under the section. -/
theorem star_of_section (F : PsiSpace A → PsiSpace B) (h : Continuous F)
    (hb : B.Nonempty) (f : ℕ → ℕ) (s : ∀ n, F (nat (f n)) = nat n) :
    Function.Injective f ∧ KatetovStarMap A B f := by
  have inj : Function.Injective f := by
    intro i j e
    exact nat.inj ((s i).symm.trans ((congrArg (fun x => F (nat x)) e).trans (s j)))
  have pull (a : A) (U : Set (PsiSpace B)) (o : IsOpen U) (m : F (point a) ∈ U) :
      AlmostSubset (f ⁻¹' a.val) (nat ⁻¹' U) := by
    have t := (o.preimage h) a m
    apply (t.preimage inj.injOn).subset
    intro n hn
    exact ⟨hn.1,fun e => hn.2 (show nat n ∈ U by rw [← s n]; exact e)⟩
  refine ⟨inj,fun a ha => ?_⟩
  cases e : F (point ⟨a,ha⟩) with
  | point b =>
    have g := pull ⟨a,ha⟩ (basic b ∅) (isOpen_basic _ _) (e.symm ▸ mem_basic _ _)
    exact ⟨_,b.property,g.trans (almostSubset_of_subset fun _ hx => (inl_mem_basic_iff.mp hx).1)⟩
  | nat n =>
    obtain ⟨b,m⟩ := hb
    have g := pull ⟨a,ha⟩ {nat n} (isOpen_singleton_nat _) e
    exact ⟨b,m,g.trans ((finite_singleton n).subset fun _ hx => nat.inj hx.1)⟩

theorem PsiBelow.injectiveStar (h : PsiBelow A B) (ha : ADFamily A) (hb : B.Nonempty) :
    InjectiveStar A B := by
  classical
  obtain ⟨F,hf,g⟩ := h
  have get (n : ℕ) : ∃ m, F (nat m) = nat n := by
    obtain ⟨x,hx⟩ := g (nat n)
    obtain ⟨_,e,⟨m,rfl⟩⟩ := dense_iff_inter_open.mp (denseRange_nat ha.1) _
      ((isOpen_singleton_nat n).preimage hf) ⟨x,hx⟩
    exact ⟨m,e⟩
  choose f s using get
  exact ⟨f,star_of_section F hf hb f s⟩

theorem PsiBelow.katetov (h : PsiBelow A B) (ha : MAD A) (hb : MAD B) :
    Katetov (generatedIdeal A) (generatedIdeal B) :=
  (h.injectiveStar ha.1.2 hb.1.1.nonempty).katetov

/-- A continuous comparison that fixes the natural points is
equivalent to an identity row test. Maximality on the source makes
the comparison automatically onto. -/
theorem over_nat_iff (ha : MAD A) (hb : MAD B) :
    (∃ F : PsiSpace A → PsiSpace B, Continuous F ∧ Function.Surjective F ∧
      ∀ n, F (nat n) = nat n) ↔ KatetovStarMap A B id := by
  classical
  constructor
  · rintro ⟨F,h,_,e⟩
    exact (star_of_section F h hb.1.1.nonempty id e).2
  intro h
  have chooseRow (a : A) : ∃ b : B, AlmostSubset a.val b.val := by
    obtain ⟨b,m,s⟩ := h a.val a.property
    exact ⟨⟨b,m⟩,s⟩
  choose r p using chooseRow
  let F : PsiSpace A → PsiSpace B
    | nat n => nat n
    | point a => point (r a)
  refine ⟨F,continuous_def.mpr ?_,?_,fun _ => rfl⟩
  · intro U hu a m
    exact (p a).trans (hu (r a) m)
  intro x
  cases x with
  | nat n => exact ⟨nat n,rfl⟩
  | point b =>
    obtain ⟨a,m,i⟩ := ha.2 _ (hb.1.2.1 _ b.property)
    have eq : r ⟨a,m⟩ = b := by
      by_contra ne
      apply i.diff (p ⟨a,m⟩)
      apply (hb.1.2.2 _ (r ⟨a,m⟩).property _ b.property (fun e => ne (Subtype.ext e))).subset
      exact fun _ hx => ⟨not_not.mp fun h => hx.2 ⟨hx.1.2,h⟩,hx.1.1⟩
    exact ⟨point ⟨a,m⟩,congrArg point eq⟩

theorem psiBelow_of_refines (ha : MAD A) (hb : MAD B) (r : RowRefines A B) :
    PsiBelow A B := by
  have t : KatetovStarMap A B id := by
    intro a h
    obtain ⟨b,m,u⟩ := r a h
    exact ⟨b,m,almostSubset_of_subset u⟩
  obtain ⟨F,o,s,_⟩ := (over_nat_iff ha hb).mpr t
  exact ⟨F,o,s⟩

/-- Every Ψ-space of a MAD is a strict continuous image of another
one with continuum-many nonisolated points. -/
theorem psi_strict_predecessor (ha : MAD A) :
    ∃ B, MAD B ∧ #B = 𝔠 ∧ PsiBelow B A ∧ ¬ PsiBelow A B := by
  obtain ⟨B,m,e,r,l⟩ := mad_strict_refinement ha
  exact ⟨B,m,e,psiBelow_of_refines m ha r,fun h => l.2 (h.katetov ha m)⟩

/-- The local Katětov antichain gives a topological one on the very
same families, not just on finite edits of their representatives. -/
theorem psi_antichain (ha : MAD A) :
    ∃ E : Set (Set (Set ℕ)), #E = 𝔠 ∧ E.Pairwise (fun U V => ¬ PsiBelow U V) ∧
      ∀ U ∈ E, MAD U ∧ #U = 𝔠 ∧ PsiBelow U A := by
  obtain ⟨E,c,q,p⟩ := katetov_antichain_below ha
  refine ⟨E,c,?_,fun U h => ⟨(p U h).1,(p U h).2.1,
    psiBelow_of_refines (p U h).1 ha (p U h).2.2.1⟩⟩
  intro U hu V hv n h
  exact (q hu hv n).1 (h.katetov (p U hu).1 (p V hv).1)

end InfinitaryCombinatorics.TBE.PsiSpace

import InfinitaryCombinatorics.MAD.CommonPositiveSupport

/-!
# The exact obstruction to answering all positive requests

On a fixed common positive domain, fix even the ideal used in every
request. The complements of individual members give continuum many
tests admitting no common answer. Every smaller subfamily has continuum
many answers inside the original domain.
-/

namespace InfinitaryCombinatorics.MADTheory.CommonPositiveFamily
open Set Cardinal SetIdeal Invariants FSigmaRequest

variable {I : Type} {J : I → SetIdeal ℕ} {A : Set (Set ℕ)} {X : Set ℕ}

theorem many_hits (h : CommonPositiveFamily J A)
    (pc : pseudoIntersectionNumber = 𝔠) (size : #I < 𝔠)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (live : ∀ i, Positive (generatedMod (J i) A) X)
    {R : Type} (small : #R < 𝔠) (L : R → SetIdeal ℕ)
    (adm : ∀ r, Admissible (L r)) (borel : ∀ r, FSigma (L r)) (Y : R → Set ℕ)
    (pos : ∀ r, Positive (generatedMod (L r) A) (Y r ∩ X)) :
    #{a ∈ A | a ⊆ X ∧ ∀ r, Positive (L r) (Y r ∩ a)} = 𝔠 := by
  let t (r : R) : FSigmaRequest := ⟨L r,adm r,borel r,Y r⟩
  have ready : Ready J A X (range t) := by
    refine ⟨live,?_⟩
    rintro _ ⟨r,rfl⟩
    exact pos r
  have eq (a : Set ℕ) : Solves X (range t) a ↔
      a ⊆ X ∧ ∀ r, Positive (L r) (Y r ∩ a) := by
    refine and_congr_right fun _ => ⟨fun f r => f _ (mem_range_self r),?_⟩
    rintro f _ ⟨r,rfl⟩
    exact f r
  simpa only [eq] using h.many pc size ad fs (mk_range_le.trans_lt small) ready

theorem request_threshold (h : CommonPositiveFamily J A)
    (pc : pseudoIntersectionNumber = 𝔠) (size : #I < 𝔠)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (live : ∀ i, Positive (generatedMod (J i) A) X) (i : I) :
    IsLeast {κ : Cardinal.{0} | ∃ (R : Type) (Y : R → Set ℕ), #R = κ ∧
      (∀ r, Positive (generatedMod (J i) A) (Y r ∩ X)) ∧
      ¬ ∃ a ∈ A, a ⊆ X ∧ ∀ r, Positive (J i) (Y r ∩ a)} 𝔠 := by
  constructor
  · refine ⟨A,fun r => r.valᶜ,h.card pc,?_,?_⟩
    · intro r sm
      let K := generatedMod (J i) A
      apply live i
      apply K.subset_small (K.union_small (generatedMod_mem (J i) r.property) sm)
      exact fun k m => (em (k ∈ r.val)).imp_right fun out => ⟨out,m⟩
    · rintro ⟨a,m,_,hit⟩
      apply hit ⟨a,m⟩
      exact (J i).subset_small (J i).empty_small fun _ z => z.1 z.2
  · rintro κ ⟨R,Y,rfl,pos,miss⟩
    apply le_of_not_gt
    intro lt
    have eq := h.many_hits pc size ad fs live lt (fun _ => J i)
      (fun _ => ad i) (fun _ => fs i) Y pos
    obtain ⟨a,m,s⟩ := (aleph0_le_mk_set.mp (aleph0_le_continuum.trans_eq eq.symm)).nonempty
    exact miss ⟨a,m,s⟩

end InfinitaryCombinatorics.MADTheory.CommonPositiveFamily

import InfinitaryCombinatorics.Bridges.PaperLib.Independent
import InfinitaryCombinatorics.Invariants.Classical
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Zorn

/-! The classical independence number. A maximal family has an
unreaped family of finite Boolean combinations, including the empty
combination. The independence predicate is the one used for Hausdorff's
construction in the partition library. -/
namespace InfinitaryCombinatorics.Invariants
open PaperLib Set Cardinal
universe u

theorem extend_independent {X : Type u} {F : Set (Set X)} (hf : IsIndependentFamily F) :
    ∃ A, F ⊆ A ∧ Maximal IsIndependentFamily A := by
  classical
  have hub : ∀ c ⊆ {B : Set (Set X) | IsIndependentFamily B},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ B ∈ {B | IsIndependentFamily B}, ∀ D ∈ c, D ⊆ B := by
    intro c hc hchain hn
    refine ⟨⋃₀ c,?_,fun _ h => subset_sUnion_of_mem h⟩
    intro p q hp hq hd
    obtain ⟨A,ha,he⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion hn
      hchain.directedOn ((p.finite_toSet).union q.finite_toSet) (union_subset hp hq)
    exact (hc ha : IsIndependentFamily A) p q (subset_union_left.trans he)
      (subset_union_right.trans he) hd
  exact zorn_subset_nonempty _ hub F hf

theorem exists_maximal_independent_large (X : Type u) [Infinite X] :
    ∃ A : Set (Set X), Maximal IsIndependentFamily A ∧ #A = 2 ^ #X := by
  obtain ⟨F,hf,e⟩ := exists_isIndependentFamily_card_two_pow X
  obtain ⟨A,ha,hm⟩ := extend_independent hf
  exact ⟨A,hm,le_antisymm ((mk_set_le A).trans_eq (mk_set (α := X))) (e.ge.trans (mk_le_mk_of_subset ha))⟩

def cell (p q : Finset (Set ℕ)) : Set ℕ :=
  (⋂ x ∈ p, x) ∩ (⋂ y ∈ q, yᶜ)

def cells (F : Set (Set ℕ)) : Set (Set ℕ) :=
  {s | ∃ p q : Finset (Set ℕ), ↑p ⊆ F ∧ ↑q ⊆ F ∧ Disjoint p q ∧ cell p q = s}

variable {F : Set (Set ℕ)}

theorem independent_insert {s : Set ℕ} (h : ∀ a ∈ cells F, R0.Splits s a) :
    IsIndependentFamily (insert s F) := by
  classical
  intro p q hp hq hd
  have erase (a : Finset (Set ℕ)) (ha : ↑a ⊆ insert s F) : ↑(a.erase s) ⊆ F :=
    fun x hx => (mem_insert_iff.mp (ha (Finset.mem_erase.mp hx).2)).resolve_left
      (Finset.mem_erase.mp hx).1
  have hs := h _ ⟨p.erase s,q.erase s,erase p hp,erase q hq,
    hd.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),rfl⟩
  have hi : (cell p q).Infinite := by
    by_cases e : s ∈ q
    · apply hs.2.mono
      rintro x ⟨⟨h₁,h₂⟩,hx⟩
      refine ⟨mem_iInter₂.mpr fun a ha => ?_,mem_iInter₂.mpr fun a ha => ?_⟩
      · exact mem_iInter₂.mp h₁ a (Finset.mem_erase.mpr
          ⟨fun he => Finset.disjoint_left.mp hd ha (he.symm ▸ e),ha⟩)
      · by_cases he : a = s
        · subst a; exact hx
        · exact mem_iInter₂.mp h₂ a (Finset.mem_erase.mpr ⟨he,ha⟩)
    · apply hs.1.mono
      rintro x ⟨⟨h₁,h₂⟩,hx⟩
      refine ⟨mem_iInter₂.mpr fun a ha => ?_,mem_iInter₂.mpr fun a ha => ?_⟩
      · by_cases he : a = s
        · subst a; exact hx
        · exact mem_iInter₂.mp h₁ a (Finset.mem_erase.mpr ⟨he,ha⟩)
      · exact mem_iInter₂.mp h₂ a (Finset.mem_erase.mpr ⟨fun he => e (he ▸ ha),ha⟩)
  exact le_antisymm (mk_set_le _) (mk_nat.trans_le (aleph0_le_mk_iff.mpr hi.to_subtype))

theorem cells_unreaped (h : Maximal IsIndependentFamily F) : Unreaped (cells F) := by
  constructor
  · rintro _ ⟨p,q,hp,hq,hd,rfl⟩
    exact h.1.infinite_inter_compl hp hq hd
  · intro s
    by_contra! hs
    have hm : s ∈ F := h.2 (independent_insert hs) (subset_insert _ _) (mem_insert _ _)
    have he : s ∈ cells F := by
      refine ⟨{s},∅,by simpa using hm,by simp,by simp,?_⟩
      simp [cell]
    exact (hs s he).2 (AlmostSubset.refl _)

private theorem cells_bound (F : Set (Set ℕ)) : #(cells F) ≤ max ℵ₀ #F := by
  classical
  let f (s : Finset F) := s.image (fun x => x.val)
  have lift (s : Finset (Set ℕ)) (hs : ↑s ⊆ F) : ∃ t, f t = s := by
    refine ⟨s.attach.image (fun x => ⟨x.val,hs x.property⟩),?_⟩
    ext x
    constructor
    · intro h
      obtain ⟨_,hy,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
      exact z.property
    · intro hx
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr
        ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩
  let g (p : Finset F × Finset F) := cell (f p.1) (f p.2)
  have sub : cells F ⊆ range g := by
    rintro _ ⟨p,q,hp,hq,_,rfl⟩
    obtain ⟨a,rfl⟩ := lift p hp
    obtain ⟨b,rfl⟩ := lift q hq
    exact ⟨(a,b),rfl⟩
  have l : #(Finset F) ≤ max ℵ₀ #F := by
    by_cases h : F.Finite
    · letI := h.fintype
      exact (mk_lt_aleph0_iff.mpr (inferInstance : Finite (Finset F))).le.trans (le_max_left _ _)
    · letI := (show F.Infinite from h).to_subtype
      rw [mk_finset_of_infinite]
      exact le_max_right _ _
  refine (mk_le_mk_of_subset sub).trans (mk_range_le.trans ?_)
  rw [mk_prod,lift_id]
  exact (mul_le_mul' l l).trans_eq (mul_eq_self (le_max_left _ _))

noncomputable def independenceNumber := minimumSize (Maximal (IsIndependentFamily (α := ℕ)))

theorem independence_bounds : reapingNumber ≤ independenceNumber ∧ independenceNumber ≤ 𝔠 := by
  obtain ⟨A,hA,e⟩ := exists_maximal_independent_large ℕ
  obtain ⟨F,hF,hf⟩ := minimumSize_attained ⟨_,hA⟩
  have hr := (minimumSize_le (cells_unreaped hF)).trans (cells_bound F)
  rw [mk_nat,two_power_aleph0] at e
  exact ⟨((le_max_iff.mp hr).resolve_left aleph0_lt_reaping.not_ge).trans_eq hf,
    (minimumSize_le hA).trans_eq e⟩

end InfinitaryCombinatorics.Invariants

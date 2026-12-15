import InfinitaryCombinatorics.MAD.Ideal

/-! Almost disjointness modulo an arbitrary ideal. Positive sets play the
role of infinite sets. Infinite-family and local maximality are distinguished. -/
namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal
universe u
variable {X : Type u} {J : SetIdeal X} {A : Set (Set X)}

def ADMod (J : SetIdeal X) (A : Set (Set X)) : Prop :=
  (∀ a ∈ A, Positive J a) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → J.Small (· ∈ (a ∩ b : Set X))

def MaximalMod (J : SetIdeal X) (A : Set (Set X)) : Prop :=
  ADMod J A ∧ ∀ s, Positive J s → ∃ a ∈ A, Positive J (s ∩ a)

theorem adMod_fin (A : Set (Set X)) : ADMod (PcfProject.Ideal.finiteSet X) A ↔ ADFamily A :=
  Iff.rfl

theorem mad_iff_maximalMod (A : Set (Set X)) :
    MAD A ↔ A.Infinite ∧ MaximalMod (PcfProject.Ideal.finiteSet X) A :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem ADMod.insert {s : Set X} (h : ADMod J A) (hs : Positive J s)
    (ho : ∀ a ∈ A, J.Small (· ∈ (s ∩ a : Set X))) : ADMod J (insert s A) := by
  constructor
  · intro a hm
    rcases mem_insert_iff.mp hm with rfl | ha
    · exact hs
    · exact h.1 a ha
  · intro a ham b hbm hn
    rcases mem_insert_iff.mp ham with rfl | ha <;> rcases mem_insert_iff.mp hbm with rfl | hb
    · exact (hn rfl).elim
    · exact ho _ hb
    · rw [inter_comm]
      exact ho _ ha
    · exact h.2 _ ha _ hb hn

theorem maximalMod_iff (ha : ADMod J A) :
    MaximalMod J A ↔ ∀ B, ADMod J B → A ⊆ B → B = A := by
  constructor
  · intro h B hb hsub
    apply Subset.antisymm _ hsub
    intro b hm
    obtain ⟨a,ham,hi⟩ := h.2 b (hb.1 b hm)
    by_contra hn
    exact hi (hb.2 b hm a (hsub ham) (fun he => hn (he.symm ▸ ham)))
  · intro h
    refine ⟨ha, fun s hs => ?_⟩
    by_contra he
    have ho (a) (hm : a ∈ A) : J.Small (· ∈ (s ∩ a : Set X)) :=
      Classical.byContradiction fun hn => he ⟨a,hm,hn⟩
    have hm : s ∈ A := h _ (ha.insert hs ho) (subset_insert s A) ▸ mem_insert s A
    exact hs (by simpa using ho s hm)

theorem ADMod.extend (ha : ADMod J A) : ∃ B, A ⊆ B ∧ MaximalMod J B := by
  have hub : ∀ c ⊆ {B | ADMod J B}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ B ∈ {B | ADMod J B}, ∀ D ∈ c, D ⊆ B := by
    intro c hc hchain _
    refine ⟨⋃₀ c, ?_, fun _ hm => subset_sUnion_of_mem hm⟩
    constructor
    · rintro a ⟨B,hB,ha⟩
      exact (hc hB).1 a ha
    · rintro a ⟨B,hB,ha⟩ b ⟨D,hD,hb⟩ hn
      by_cases he : B = D
      · subst D
        exact (hc hB).2 _ ha _ hb hn
      · rcases hchain hB hD he with h | h
        · exact (hc hD).2 _ (h ha) _ hb hn
        · exact (hc hB).2 _ ha _ (h hb) hn
  obtain ⟨B,hs,hm⟩ := zorn_subset_nonempty _ hub A ha
  exact ⟨B, hs, (maximalMod_iff hm.1).mpr
    (fun C hc hbc => Subset.antisymm (hm.2 hc hbc) hbc)⟩

/-- Restrict to the infinite traces. Maximality survives even when the
restriction collapses to a finite family. -/
def restrictFamily (A : Set (Set X)) (s : Set X) : Set (Set X) :=
  {t | t.Infinite ∧ ∃ a ∈ A, t = s ∩ a}

theorem restrict_maximal (ha : MAD A) (s : Set X) : MaximalOn (restrictFamily A s) s := by
  refine ⟨⟨fun _ h => h.1, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨_,a,hm,rfl⟩ _ ⟨_,b,hn,rfl⟩ h
    exact (ha.1.2.2 _ hm _ hn (fun he => h (he ▸ rfl))).subset
      (fun _ hx => ⟨hx.1.2, hx.2.2⟩)
  · rintro _ ⟨_,a,_,rfl⟩
    exact inter_subset_left
  · intro t hts ht
    obtain ⟨a,hm,hi⟩ := ha.2 t ht
    exact ⟨s ∩ a, ⟨hi.mono (inter_subset_inter_left _ hts), a, hm, rfl⟩,
      (by apply hi.mono; exact fun _ hx => ⟨hx.1, hts hx.1, hx.2⟩)⟩

end InfinitaryCombinatorics.MADTheory

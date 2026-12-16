import InfinitaryCombinatorics.PCF.ClubMarginal

/-!
# Retain all the clubs and all the scores in one original law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

structure GlobalScoreLaw (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (V : Ideal (Point δ)) (f : ℕ → Cardinal.{u}) : Prop where
  ultra : V.IsUltrafilterDual
  source : V.Eventually E
  clubs : ∀ D, IsClub D → V.Eventually D
  actual : ∀ n, HasTrueCofinality (frame (horizontalRow k n) V) (length (f n))

theorem global_score_law (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hg : ∀ n D, IsClub D → (ClubScoreTest k E f n D).Nonempty) :
    ∃ V, GlobalScoreLaw k E V f := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  let A := ℕ × {D : Set (Point δ) // IsClub D}
  let B (p : A) := ClubScoreTest k E f p.1 p.2.val
  let p₀ : A := (0,⟨univ,IsClub.univ⟩)
  have hu (p : A) : ∃ V ∈ B p, V.IsUltrafilterDual := by
    obtain ⟨V,hV⟩ := hg p.1 _ p.2.property
    exact ⟨V,hV,hV.1⟩
  have he (p q : A) : ∃ t, B t ⊆ B p ∧ B t ⊆ B q :=
    ⟨(max p.1 q.1,⟨_,p.2.property.inter hco q.2.property⟩),
      ClubScoreTest.mono (le_max_left _ _) inter_subset_left,
      ClubScoreTest.mono (le_max_right _ _) inter_subset_right⟩
  obtain ⟨V,hV⟩ := law_cluster_of_directed ⟨p₀⟩ hu he
  refine ⟨V,(hV p₀).ultra,?_,?_,?_⟩
  · exact (hV p₀).retain fun U hU => U.eventually_mono hU.2.1 fun _ hi => hi.1
  · intro D hD
    exact (hV (0,⟨D,hD⟩)).retain fun U hU => U.eventually_mono hU.2.1 fun _ hi => hi.2
  intro n
  exact (h.reading n).closed (hV (n+1,p₀.2)) (fun _ hu => hu.1)
    (fun _ hu => hu.2.2 n (lt_add_one _))

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.AnchorStockTrace

/-!
# Closed cut laws with an exact stationary second marginal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

structure ClubReservoir (E : Set (Point δ)) (P : Point δ → Set (Ideal (Point δ)))
    : Prop extends ClubPressure E P where
  full : ∀ T ⊆ E, PcfProject.Stationary T → PcfProject.Stationary (clubSites P T)

theorem TracePlateau.reservoir (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (ha : d ≤ a)
    (hs : PcfProject.Stationary (anchorStock k μ G E a)) :
    ClubReservoir (anchorStock k μ G E a) (HighContact k (anchorStock k μ G E a) a) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  let A := anchorStock k μ G E a
  have qA := q.restrict hs (show A ⊆ E from fun _ h' => h'.1)
  have all (Y) (ht : Y ⊆ A) (hy : PcfProject.Stationary Y) :
      PcfProject.Stationary (clubSites (HighContact k A a) Y) := by
    refine stationary_mono ?_ (q.subtrace h hd ha ht hy)
    rintro i ⟨K,⟨hK,hf,htc⟩,_⟩
    exact ⟨K,⟨hK.enlarge ht,hf,htc⟩,K.eventually_mono hK.sites fun _ h' => h'.1⟩
  refine ⟨⟨fun _ _ h' => h'.1,fun _ _ hc => qA.contact_cluster h ha hc,?_⟩,all⟩
  intro D hD
  refine stationary_mono ?_ (all _ inter_subset_left (stationary_inter_isClub hco hs hD))
  rintro i ⟨U,hh⟩
  exact ⟨U,clubWindow_mono inter_subset_right hh⟩

end InfinitaryCombinatorics.PCF

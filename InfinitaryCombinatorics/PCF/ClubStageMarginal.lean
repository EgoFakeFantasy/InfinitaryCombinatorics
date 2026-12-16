import InfinitaryCombinatorics.PCF.ClubJointBound

/-!
# At a fixed finite stage no further strengthening of the outer ideal is needed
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

theorem ClubScoreTower.finite_source (w : ClubScoreTower k E P s W)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hU : U.IsUltrafilterDual) (he : (pressureIdeal (W n) hd h.uncountable).Le U) :
    ∃ V f, GlobalScoreLaw k E V f ∧
      ∀ m < n, HasTrueCofinality (frame (s m) U) (length (f m)) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  choose y _hy hy using fun m => (w.scores m).realize hU
  let A := {D : Set (Point δ) // IsClub D}
  let B (D : A) := ClubScoreTest k E y n D.val
  let d₀ : A := ⟨univ,IsClub.univ⟩
  have hv (D : A) : ∃ V ∈ B D, V.IsUltrafilterDual := by
    obtain ⟨V,hV⟩ := w.test h hd hU he (f := y) (fun m _ => hy m) D.property
    exact ⟨V,hV,hV.1⟩
  have hg (D F : A) : ∃ t, B t ⊆ B D ∧ B t ⊆ B F :=
    ⟨⟨_,D.property.inter hco F.property⟩,
      ClubScoreTest.mono le_rfl inter_subset_left,ClubScoreTest.mono le_rfl inter_subset_right⟩
  obtain ⟨V,hV⟩ := law_cluster_of_directed ⟨d₀⟩ hv hg
  choose f _hf hf using fun m => (h.reading m).realize (hV d₀).ultra
  refine ⟨V,f,⟨(hV d₀).ultra,?_,?_,hf⟩,?_⟩
  · exact (hV d₀).retain fun L hl => L.eventually_mono hl.2.1 fun _ hi => hi.1
  · intro D hD
    exact (hV ⟨D,hD⟩).retain fun L hl => L.eventually_mono hl.2.1 fun _ hi => hi.2
  intro m hm
  have hr := (h.reading m).closed (τ := y m) (hV d₀) (fun _ hl => hl.1)
    (fun _ hl => hl.2.2 m hm)
  exact unique_tcf _ hr (hf m) ▸ hy m

end InfinitaryCombinatorics.PCF

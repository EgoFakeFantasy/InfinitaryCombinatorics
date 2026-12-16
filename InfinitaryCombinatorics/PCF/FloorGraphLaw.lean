import InfinitaryCombinatorics.PCF.RectangleFloor

/-!
# The bottom generator is an exact test on every escaping graph
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

theorem rowRectangle.graph_le (he : K.Le U) (hd : HeightDiverges U g) :
    (rowRectangle K).Le (U.pushforward fun j => (j,g j+1)) := by
  rintro T ⟨b,hb⟩
  apply U.subset_small (U.eventually_and
    (he _ hb : U.Eventually fun j => ∀ m > b, ¬ T (j,m)) (hd b))
  exact fun j hj hn => hn.1 _ (Nat.lt_succ_of_lt hn.2) hj

theorem RectangleFloor.graph (q : RectangleFloor k K ρ τ)
    (h : CutRowData k μ G C) (hu : U.IsUltrafilterDual)
    (he : K.Le U) (hd : HeightDiverges U g)
    (ht : HasTrueCofinality (frame (pairedRow k g) U) (length ν)) :
    ρ ≤ ν ∧ ν ≤ τ ∧ (ν = ρ ↔ U.Eventually fun j => (j,g j+1) ∈ G ρ) := by
  have hv : ν ∈ rectangleValues k K :=
    ⟨_,hu.pushforward _,rowRectangle.graph_le he hd,
      (raw_height_iff h.aleph h.size hu g ν).mpr ht⟩
  refine ⟨q.minimum.2 hv,q.upper _ hv,⟨?_,fun he' => ?_⟩⟩
  · rintro rfl
    exact pairedRow_generator h.aleph h.size h.system hu ht
  exact le_antisymm (pairedRow_le_of_generator h.aleph h.size h.system hu ht he') (q.minimum.2 hv)

theorem RectangleFloor.scale (q : RectangleFloor k K ρ τ) (h : CutRowData k μ G C)
    (hj : J.IsProper) (he : K.Le J) (hd : HeightDiverges J g)
    (hm : J.Eventually fun j => (j,g j+1) ∈ G ρ) :
    HasTrueCofinality (frame (pairedRow k g) J) (length ρ) := by
  have hr (j) : (pairedRow k g j).IsRegular := finStep_regular (h.aleph j) _
  apply tcf_of_all_extensions hr (fun j => (h.size j).trans (lt_finStep_succ _ _)) hj
  intro V hv hl
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed hr hv
  have hξ := (q.graph h hv (Ideal.le_trans he hl) (fun n => hl _ (hd n)) ht).2.2.mpr (hl _ hm)
  exact hξ ▸ ht

theorem RectangleFloor.off (q : RectangleFloor k K ρ τ) (h : CutRowData k μ G C)
    (hu : U.IsUltrafilterDual) (he : K.Le U) (hd : HeightDiverges U g)
    (hm : U.Eventually fun j => (j,g j+1) ∉ G ρ) :
    ∃ ν, ρ < ν ∧ ν ≤ τ ∧ HasTrueCofinality (frame (pairedRow k g) U) (length ν) := by
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k g)
    (fun j => finStep_regular (h.aleph j) _) hu
  obtain ⟨hl,hb,_⟩ := q.graph h hu he hd ht
  exact ⟨ν,hl.lt_of_ne (pairedRow_ne_of_avoid h.aleph h.size h.system hu ht hm).symm,hb,ht⟩

end InfinitaryCombinatorics.PCF

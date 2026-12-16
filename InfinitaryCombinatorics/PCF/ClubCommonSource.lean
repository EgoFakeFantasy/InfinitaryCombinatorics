import InfinitaryCombinatorics.PCF.ClubScoreTransfer

/-!
# A joint original readout for all the fixed rows of any extending outer ultrafilter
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

theorem ClubScoreTower.source (w : ClubScoreTower k E P s W) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hU : U.IsUltrafilterDual)
    (he : (w.join hd h.uncountable).Le U) :
    ∃ V f, GlobalScoreLaw k E V f ∧
      ∀ n, HasTrueCofinality (frame (s n) U) (length (f n)) := by
  choose f _hf ht using fun n => (w.scores n).realize hU
  obtain ⟨V,hV⟩ := global_score_law (E := E) (f := f) h hd fun n _ hD =>
    w.test h hd hU (Ideal.le_trans (w.stage hd h.uncountable n) he) (fun m _ => ht m) hD
  exact ⟨V,f,hV,ht⟩

theorem ClubScoreTower.same (w : ClubScoreTower k E P s W) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hU : U.IsUltrafilterDual)
    (he : (w.join hd h.uncountable).Le U) :
    ∃ V : Ideal (Point δ), V.IsUltrafilterDual ∧ V.Eventually E ∧
      (∀ D : Set (Point δ), IsClub D → V.Eventually D) ∧
      ∀ n (τ : Cardinal.{u}), HasTrueCofinality (frame (s n) U) (length τ) ↔
        HasTrueCofinality (frame (horizontalRow k n) V) (length τ) := by
  obtain ⟨V,f,hV,ht⟩ := w.source h hd hU he
  exact ⟨V,hV.ultra,hV.source,hV.clubs,fun n _ =>
    ⟨fun hr => unique_tcf _ (ht n) hr ▸ hV.actual n,
      fun hr => unique_tcf _ (hV.actual n) hr ▸ ht n⟩⟩

end InfinitaryCombinatorics.PCF

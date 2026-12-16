import InfinitaryCombinatorics.PCF.CutPanelFailure

/-!
# The complete window front is independent of the generator family
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
def panelGap (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (a : ℕ) (T : Set (Point δ)) : Set (Point δ) :=
  {i | Order.cof (Iio i) = ℵ₀ ∧ (∃ l, l < i) ∧ ¬ PanelCover k (E ∩ T) i a}

theorem CutRowData.cap_hats (h : CutRowData k μ G C) (i : Point δ) :
    LowArrayCap k i (cutHats k G i) := by
  classical
  obtain ⟨F,hF,hs⟩ := h.cut_test i
  have hc : ∀ B ∈ F.image G, LowArrayCap k i B := by
    intro B hB
    obtain ⟨ν,hν,rfl⟩ := Finset.mem_image.mp hB
    exact h.system.cap (hF _ hν)
  intro τ ht
  apply LowArrayCap.combine hc τ
  refine ht.mono ?_
  rintro x ⟨r,hr⟩
  obtain ⟨ν,hν,hx⟩ := hs r
  exact ⟨G ν,Finset.mem_image.mpr ⟨ν,hν,rfl⟩,hx hr⟩

theorem CutRowData.contact_gap (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (T : Set (Point δ)) :
    clubSites (HighContact k E a) T = panelGap k E a T := by
  ext i
  constructor
  · rintro ⟨U,⟨w,hi,τ,v⟩,ht⟩
    have ws : CutLaw (E ∩ T) i U := ⟨w.ultra,U.eventually_mono (U.eventually_and w.sites ht)
      (fun _ hj => ⟨⟨hj.1.1,hj.2⟩,hj.1.2⟩),w.finalSeg⟩
    refine ⟨hi,?_,v.no_panel h ws hp⟩
    by_contra hn
    exact w.ultra.1.not_eventually_of_forall_not (fun j hj => hn ⟨j,hj.2⟩) w.sites
  rw [h.contact_sites q hd ha hp]
  rintro ⟨hi,hl,hn⟩
  refine ⟨hi,fun b => ⟨hl,?_⟩⟩
  intro l hli
  by_contra h'
  refine hn ⟨b,l,hli,_,h.cap_hats i,?_⟩
  intro j hj hj' hi'
  by_contra hh
  exact h' ⟨j,hj.2,⟨hj.1,hi',fun n hn' hn'' hmem => hh ⟨n,hn',hn'',hmem⟩⟩,hj'⟩

end InfinitaryCombinatorics.PCF

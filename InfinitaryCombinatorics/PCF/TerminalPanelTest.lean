import InfinitaryCombinatorics.PCF.CutPanelFilter

/-!
# A single vertical hat suffices once the actual cutoff is reached
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {H : Point δ → ℕ → Point δ → Prop}
  {R : Set (Point δ)} {l : Point δ} {s : Point δ → Point δ}
def missesTerminal (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (i : Point δ) (n : ℕ) (j : Point δ) : Prop :=
  (j,n+1) ∉ G (horizontalRow k 0 i)

theorem CutRowData.single_panel_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (hi : ∀ r ≥ a, (i,r+1) ∈ G (horizontalRow k 0 i)) (T : Set (Point δ)) :
    (∀ b, i ∈ panelSites E (missesTerminal k G) a b T) ↔
      ∃ U, CutLaw E i U ∧ U.Eventually T ∧ ∃ τ, FullRowsOn k U i a τ := by
  rw [panelSites_iff]
  constructor
  · rintro ⟨U,w,ht,hs⟩
    refine ⟨U,w,ht,(h.full_iff q hd ha hp w).mpr ?_⟩
    intro n hn
    obtain ⟨ν,_,hv⟩ := (h.reading (n+1)).realize w.ultra
    apply (h.jump_hat_iff q hd w (hp.trans_le hn) hv).mp
    refine le_of_not_gt fun hh => ?_
    have he := h.single_hat_of_short q hd w hv hh (fun _ hl => hi _ (hn.trans hl))
    exact w.ultra.1.not_eventually_of_forall_not (fun _ hj => hj.1 hj.2)
      (U.eventually_and (hs n hn) he)
  rintro ⟨U,w,ht,hs⟩
  exact ⟨U,w,ht,fun n hn => U.eventually_mono
    ((h.full_iff q hd ha hp w).mp hs n hn) fun _ hj hx => hj ⟨0,hx⟩⟩

theorem CutRowData.terminal_panel (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (i : Point δ) :
    ∃ b, ∀ a ≥ b, ∀ T : Set (Point δ),
      (∀ r, i ∈ panelSites E (missesTerminal k G) a r T) ↔
        ∃ U, CutLaw E i U ∧ U.Eventually T ∧ ∃ τ, FullRowsOn k U i a τ := by
  obtain ⟨l,hl⟩ := omegaStep_tail (h.aleph i) (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (h.vertical i)
    (r := fun n => (i,n+1)) (fun _ => rfl) (h.system.generates _)
  refine ⟨max (max d 1) l,fun a ha => h.single_panel_iff q hd
    (le_of_max_le_left (le_of_max_le_left ha))
    (le_of_max_le_right (le_of_max_le_left ha)) ?_⟩
  exact fun n hn => hl n ((le_of_max_le_right ha).trans hn)

end InfinitaryCombinatorics.PCF

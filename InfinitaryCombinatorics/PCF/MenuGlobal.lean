import InfinitaryCombinatorics.PCF.MenuConclusion

/-!
# Global spectral separation for actual profiles on a common system of inner tails
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R} {M : Set ℕ}
  {η : ℕ → Point δ → Cardinal.{u}} {u : Point δ → ℕ}
  {V : Set (Point δ)} {F : Cardinal.{u} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ))}

/-- Choose the cuts on the prescribed scales first, then rebuild the joint
carrier. The whole-menu conclusions have no tail-law restriction. They
only concern entries within the one common growing budget. -/
theorem SharedCutWitness.whole_menu
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h₀ : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (d : ℕ → ProfileRequest k e x L c a R) :
    ∃ g Z H η u V t F N, (∀ m, (d m).Hit i q (g m)) ∧
      ProfileRectangle k i Y Z e x q H (fun m => (d m).rank) g ∧
      OwnerBands i d g η Z q H u ∧
      WholeMenu k i a g (fun m => (d m).rank) e x q Y Z u V t F N := by
  obtain ⟨g,Z,H,η,u,hg,hz,hu⟩ := w.owner_spectra h₀ hi d
  have vp := w.profiles d hg
  obtain ⟨F,p₀⟩ := h₀.menu_atlas hi g
  obtain ⟨N,hN⟩ := p₀.matrix.cover
  obtain ⟨V,t,hv⟩ := w.menu_budget p₀ h₀ hz hu vp N
  exact ⟨g,Z,H,η,u,V,t,F,N,hg,hz,hu,w.menu_realize p₀ h₀ vp hv hN⟩

end InfinitaryCombinatorics.PCF

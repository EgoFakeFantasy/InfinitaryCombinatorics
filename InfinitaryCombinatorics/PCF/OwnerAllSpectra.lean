import InfinitaryCombinatorics.PCF.OwnerFrontier

/-!
# Whole-cell comparison and simultaneous exclusions at one and the same set of owners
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
  {d : ℕ → ProfileRequest k e x L c a R}
  {η : ℕ → Point δ → Cardinal.{u}} {u : Point δ → ℕ}

theorem SharedCutWitness.owner_spectra
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (d : ℕ → ProfileRequest k e x L c a R) :
    ∃ g Z H η u, (∀ m, (d m).Hit i q (g m)) ∧
      ProfileRectangle k i Y Z e x q H (fun m => (d m).rank) g ∧
      OwnerBands i d g η Z q H u := by
  obtain ⟨g,hg,_,Z,H,hz⟩ := w.profile_rectangle h hi d
  choose η he using fun m => (hg m).owner
  obtain ⟨u,hu⟩ := w.bands (d := d) hz h.aleph he
  exact ⟨g,Z,H,η,u,hg,hz,hu⟩

end InfinitaryCombinatorics.PCF

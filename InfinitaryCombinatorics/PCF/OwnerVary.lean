import InfinitaryCombinatorics.PCF.OwnerLeafTail

/-!
# Vary the requested column by owner and compare on one arbitrary outer law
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

theorem SharedCutWitness.select_spectra (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g)
    (hj : J.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le J)
    (hp : ∀ j, (p j).IsRegular) (ht : J.Eventually fun j => t j ≤ h j)
    (hv : J.Eventually fun j => p j ∈ ownerSpectrum Z q (endpointCofs (g (t j))) j) :
    HasTrueCofinality (frame p J) (length τ) ↔ FloorReading (k i) J (r ∘ t) τ := by
  let y (l : Point δ) := endpointCofs (g (t (q l))) l
  have hy (l) : (y l).IsRegular := endpointCofs_regular _ _
  have ha : J.Eventually fun j => p j ∈ ownerSpectrum Z q y j := by
    refine J.eventually_mono hv fun j h' =>
      ownerSpectrum.congr (endpointCofs_regular _) hy ?_ h'
    intro l hl
    simp only [y,hl]
  obtain ⟨D,_,hw,hz,ho⟩ := ownerSpectrum.sum hy hp hj ha
  have he' : ((Ideal.finiteSet ℕ).pushforward e).Le ((J.fubini D).pushforward q) := by
    rw [hw.project]
    exact he
  have hf := w.cell_tail v.sub hz he'
  have ht' : (J.fubini D).Eventually fun l => t (q l) ≤ h (q l) := by
    change ((J.fubini D).pushforward q).Eventually fun j => t j ≤ h j
    rw [hw.project]
    exact ht
  have hx := v.read (show #(Point δ) ≤ δ from (mk_ord_toType _).le)
    (J.fubini D) hw.proper_flat id (t ∘ q) hz hf ht'
  have hu : FloorReading (k i) (J.fubini D) (r ∘ (t ∘ q)) τ ↔
      FloorReading (k i) J (r ∘ t) τ := by
    change FloorReading (k i) ((J.fubini D).pushforward q) (r ∘ t) τ ↔ _
    rw [hw.project]
  exact (ho τ).trans ((hx.classify τ).trans hu)

end InfinitaryCombinatorics.PCF

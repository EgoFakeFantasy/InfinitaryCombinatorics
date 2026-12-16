import InfinitaryCombinatorics.PCF.MenuCells

/-!
# All the slots used by the menu are large for the original sum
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

theorem SharedCutWitness.menu_sites
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    {V₀ : ℕ → Point δ → Prop} (hv : LeafCeiling Y V i e x q t V₀)
    (m : ℕ) :
    (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Eventually (menuSites V q t m) := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  let W := J.fubini (innerCutLaw x)
  have hp : J.Eventually (range e) := (Ideal.finiteSet ℕ).eventually_of_forall mem_range_self
  have hz : W.Eventually V := J.eventually_mono hp hv.retain
  have hf := (w.retained (J := W) (fun _ hh => hh)).2
  have hh := (hv.on_law (l := id) hz hf).1
  exact W.eventually_mono (W.eventually_and hz (W.eventually_and (hh 0) (hh m)))
    fun _ hy => ⟨hy.1,hy.2.1,hy.2.2.le⟩

theorem SharedCutWitness.menu_budget
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (p : MenuAtlas k i g F) (h₀ : CutRowData k μ G C)
    (hv : ProfileRectangle k i Y Z e x q h (fun m => (d m).rank) g)
    (hb : OwnerBands i d g η Z q h u)
    (vp : FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x))
      (fun m => (d m).rank) g) (N : ℕ) :
    ∃ V t, LeafCeiling Y V i e x q t
      (MenuEvent k i a g (fun m => (d m).rank) Z q u F N) := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  let W := J.fubini (innerCutLaw x)
  have hp := w.source.split (Ideal.finiteSet_isProper.pushforward e) (fun _ h' => h')
  have hz : W.Eventually Z := J.eventually_mono hp.large hv.retain
  have hu : HeightDiverges (W.pushforward q) u := by
    unfold W
    rw [hp.project]
    exact hb.grow
  exact w.ceiling _ (vp.event_menu p (h₀.large i)
    (w.high h₀.aleph vp.proper (fun _ h' => h')) hz hu N)

end InfinitaryCombinatorics.PCF

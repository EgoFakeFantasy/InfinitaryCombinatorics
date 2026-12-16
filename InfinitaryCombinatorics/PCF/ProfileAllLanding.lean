import InfinitaryCombinatorics.PCF.ProfileSources

/-!
# From countably many actual split-scale cuts to one rectangular profile comparison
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
  {I : Type u} {K : Ideal I} {l : I → Point δ} {t : I → ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {r : ℕ → ℕ} {h : Point δ → ℕ}
  {A : Point δ × ℕ → Cardinal.{u}} {B : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : ℕ → Point δ → Ordinal.{u}}

theorem SharedCutWitness.profiles (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (d : ℕ → ProfileRequest k e x L c a R) (hd : ∀ m, (d m).Hit i q (g m)) :
    FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x))
      (fun m => (d m).rank) g := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  let W := J.fubini (innerCutLaw x)
  have hp := (w.source.split (Ideal.finiteSet_isProper.pushforward e) (fun _ h' => h')).proper_flat
  have hb := (w.retained (J := W) (fun _ h' => h')).1
  refine ⟨hp,W.eventually_mono hb w.below,?_,?_,?_⟩
  · intro m
    obtain ⟨_,_,_,hg,_,_,hl⟩ := hd m
    exact W.eventually_mono (W.eventually_and hg.flatActual hl) fun _ ht => ⟨ht.1.1,ht.2⟩
  · intro m
    obtain ⟨_,_,_,hg,_⟩ := hd m
    exact hg.flatLimit
  intro m
  obtain ⟨_,_,_,hg,_⟩ := hd m
  exact (hg.ambient W hp (fun _ h' => h')).2

/-- All the original cuts can be chosen first, before the independent
profile table is formed. The readout works on the same leaf/column law
on both sides, whether or not it is a sum of fibre laws. -/
theorem SharedCutWitness.profile_rectangle
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (d : ℕ → ProfileRequest k e x L c a R) :
    ∃ g, (∀ m, (d m).Hit i q (g m)) ∧
      FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x))
        (fun m => (d m).rank) g ∧
      ∃ Z u, ProfileRectangle k i Y Z e x q u (fun m => (d m).rank) g := by
  choose g hg using fun m => w.hit h hi (d m)
  have hv := w.profiles d hg
  exact ⟨g,hg,hv,w.rectangle h hi hv⟩

end InfinitaryCombinatorics.PCF

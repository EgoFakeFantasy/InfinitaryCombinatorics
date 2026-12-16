import InfinitaryCombinatorics.PCF.OwnerSum

/-!
# Outer escape forces ordinary order escape of every choice of leaves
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

theorem SharedCutWitness.cell_tail (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (hy : Z ⊆ Y) (hz : U.Eventually Z)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le (U.pushforward q)) :
    ∀ j < i, U.Eventually fun l => j < l := by
  intro j hj
  have hs : ∃ s, j < e s := by
    by_contra! hn
    have hE : (Ideal.finiteSet ℕ).Eventually fun s => j < e s := w.source.cofinal j hj
    exact Ideal.finiteSet_isProper.not_eventually_of_forall_not (fun s h' => (hn s).not_gt h') hE
  obtain ⟨s,hs⟩ := hs
  have hq : U.Eventually fun l => e s < q l := he _ (w.source.cofinal _ (w.source.outer s).2)
  apply U.eventually_mono (U.eventually_and hz hq)
  intro l hl
  obtain ⟨n,_,_,hn,_,ha,_⟩ := w.trimmed.leaves l (hy hl.1)
  exact hs.trans (ha s (w.source.increasing.lt_iff_lt.mp (hl.2.trans_eq hn)))

theorem SharedCutWitness.owner_growth (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g) :
    HeightDiverges ((Ideal.finiteSet ℕ).pushforward e) h := by
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hw := w.source.split (Ideal.finiteSet_isProper.pushforward e) (fun _ h' => h')
  have hz : (K.fubini (innerCutLaw x)).Eventually Z := K.eventually_mono hw.large v.retain
  have hf := w.cell_tail v.sub hz (fun _ h' => by rw [hw.project]; exact h')
  intro n
  obtain ⟨j,hj,hh⟩ := v.grow n
  rw [← hw.project]
  exact (K.fubini _).eventually_mono ((K.fubini _).eventually_and hz (hf j hj))
    fun _ h' => hh _ h'.1 h'.2

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.ProfileTracking

/-!
# Thinning actual low cuts without imposing disintegration on the testing law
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

theorem SharedCutWitness.rectangle (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (v : FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)) r g) :
    ∃ Z u, ProfileRectangle k i Y Z e x q u r g := by
  have hm := h.continuous.singular h.strict hi h.uncountable (h.large i)
  obtain ⟨A,B,ht⟩ := v.table h.uncountable (h.large i) hm (h.vertical i)
  obtain ⟨Z,u,hu⟩ := w.ceiling (ProfileEvent k i e r g A B)
    (fun n => v.event ht n (h.strict (w.source.outer n).2))
  have hw (ρ) (hρ : ρ < k i) : ∃ s, ∀ n > s, ρ < k (e n) := by
    obtain ⟨j,hj,hj'⟩ := h.continuous i hi _ hρ
    have he : ∃ s, j < e s := by
      by_contra! hn
      have hE : (Ideal.finiteSet ℕ).Eventually fun s => j < e s := w.source.cofinal j hj
      exact Ideal.finiteSet_isProper.not_eventually_of_forall_not
        (fun s h' => (hn s).not_gt h') hE
    obtain ⟨s,hs⟩ := he
    exact ⟨s,fun n hn => hj'.trans (h.strict (hs.trans (w.source.increasing hn)))⟩
  exact ⟨Z,u,hu.sub,hu.retain,hu.grow,
    fun hI _ hp _ _ hz hf hg => ht.read hw hu hI hp hz hf hg⟩

end InfinitaryCombinatorics.PCF

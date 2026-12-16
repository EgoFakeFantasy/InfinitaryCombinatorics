import InfinitaryCombinatorics.PCF.LeafTailRecenter

/-!
# Retain all inner tails and transfer the chosen tests to arbitrary tail laws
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

theorem SharedCutWitness.ceiling (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (V : ℕ → Point δ → Prop)
    (he : ∀ n, (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Eventually (V n)) :
    ∃ Z h, LeafCeiling Y Z i e x q h V := by
  obtain ⟨u,hu,hg⟩ := w.owner_ceiling V he
  let Z := {l | l ∈ Y ∧ (0 < u (q l) → V (u (q l)) l)}
  refine ⟨Z,u,fun _ hl => hl.1,?_,?_,fun _ hl => hl.2⟩
  · intro j hj
    let D := innerCutLaw x j
    have ht : D.Eventually fun l => 0 < u j → V (u j) l := by
      by_cases hb : 0 < u j
      · exact D.eventually_mono (hu j hb) fun _ hv _ => hv
      exact D.eventually_of_forall fun _ ha => (hb ha).elim
    apply D.eventually_mono (D.eventually_and (w.trimmed.retain _ hj)
      (D.eventually_and (w.source.cells _ hj) ht))
    rintro l ⟨hl,hq,hv⟩
    refine ⟨hl,?_⟩
    rw [hq.1]
    exact hv
  intro n
  obtain ⟨j,hj,hb⟩ := hg n
  exact ⟨j,hj,fun _ hl => hb _ hl.1⟩

theorem LeafCeiling.on_law {V : ℕ → Point δ → Prop} (w : LeafCeiling Y Z i e x q h V)
    (hz : K.Eventually fun y => l y ∈ Z)
    (hf : ∀ j < i, K.Eventually fun y => j < l y) :
    HeightDiverges K (h ∘ q ∘ l) ∧ K.Eventually fun y => V (h (q (l y))) (l y) := by
  have hd : HeightDiverges K (h ∘ q ∘ l) := by
    intro n
    obtain ⟨j,hj,he⟩ := w.grow n
    exact K.eventually_mono (K.eventually_and hz (hf _ hj)) fun _ ha => he _ ha.1 ha.2
  exact ⟨hd,K.eventually_mono (K.eventually_and hz (hd 0)) fun _ ha => w.test _ ha.1 ha.2⟩

end InfinitaryCombinatorics.PCF

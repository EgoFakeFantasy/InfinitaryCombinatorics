import InfinitaryCombinatorics.PCF.SharedLeafProfiles

/-!
# Retain all actual high reads on the chosen Fréchet laws and their proper extensions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem all_tail_to_frechet (hi : ∀ U, CutLaw X i U → ∃ τ, FullRowsOn k U i a τ)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : J.IsProper)
    (hu : ∀ U, U.IsUltrafilterDual → J.Le U → CutLaw X i U)
    (ht : ∀ n, HasTrueCofinality (frame (horizontalRow k n) J) (length (c n))) :
    FullRowsOn k J i a (c 0) := by
  obtain ⟨W,hW,hJ⟩ := exists_ultrafilterDual_ideal_extending J hp
  obtain ⟨τ,hτ,hh,hw⟩ := hi W (hu W hW hJ)
  have hx (n) := horizontalRow_extension ha hp hW.1 hJ (ht n)
  have he := unique_tcf _ hτ (hx 0)
  refine ⟨ht 0,hh.trans_eq he,fun n hn => ?_⟩
  obtain ⟨ν,hν,ht',hlo⟩ := hw n hn
  have he' := unique_tcf _ ht' (hx (n+1))
  exact ⟨c (n+1),he'.symm.trans_le (hν.trans_eq he),ht (n+1),hlo.trans_eq he'⟩

theorem SharedCutSpine.inner_high (w : SharedCutSpine k E H T X i a P e x q L b c z)
    (ha : ∀ j, ℵ₀ ≤ k j) (hj : j ∈ range e) :
    FullRowsOn k (innerCutLaw x j) j a (L 0 j) := by
  have ht : j ∈ T := by
    obtain ⟨m,rfl⟩ := hj
    exact (w.outer m).1
  have u := w.inner j hj
  apply all_tail_to_frechet (c := fun n => L n j) (w.high _ (mem_insert_of_mem _ ht)) ha
    (Ideal.finiteSet_isProper.pushforward _) _ u.actual
  exact fun _ hU hle => ⟨hU,hle _ ((Ideal.finiteSet ℕ).eventually_of_forall u.sites),
    fun l hl => hle _ (u.finalSeg l hl)⟩

theorem SharedCutSpine.flat_high (w : SharedCutSpine k E H T X i a P e x q L b c z)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : J.IsProper)
    (hl : (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Le J) :
    FullRowsOn k J i a (c 0) := by
  have p := w.products ha
  exact all_tail_to_frechet (c := c) (w.high _ (mem_insert _ _)) ha hp
    (fun _ hu he => w.leaf_tail hu (fun _ h => he _ (hl _ h)))
    (fun n => horizontalRow_extension ha p.proper hp hl (p.flat n))

end InfinitaryCombinatorics.PCF

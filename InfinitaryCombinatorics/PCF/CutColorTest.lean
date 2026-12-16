import InfinitaryCombinatorics.PCF.CutColorEdge

/-!
# Finite tests for equality of the two ultrafilter marginals
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
def cutMismatch (P : Point δ → Set (Ideal (Point δ))) (T : Set (Point δ)) (x : CutFiber P) : Prop :=
  ¬ (x.site ∈ T ↔ x.law.Eventually T)

theorem CutColorEdge.compatible (h : CutColorEdge P)
    (hp : ∀ x : CutFiber P, x.law.IsProper)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (s : Finset (Set (Point δ))) :
    ((cutFiberIdeal P hd hu).extendBy (finitePredicateUnion (cutMismatch P) s)).IsProper := by
  classical
  rw [Ideal.extendBy_isProper_iff_not_eventually]
  rintro ⟨D,hD,hs⟩
  let c (i : Point δ) : Set ↥s := {t | i ∈ t.val}
  obtain ⟨x,hx,he⟩ := h _ c D hD
  apply hs x ⟨hx,x.law.eventually_mono he fun _ hj => hj.1⟩
  rintro ⟨T,hT,hne⟩
  have eq (j : Point δ) (hj : c j = c x.site) : j ∈ T ↔ x.site ∈ T := by
    change (⟨T,hT⟩ : ↥s) ∈ c j ↔ _
    rw [hj]
    rfl
  apply hne
  refine ⟨fun hn => x.law.eventually_mono he fun _ hj => (eq _ hj.2).mpr hn,?_⟩
  intro ht
  by_contra hn
  exact (hp x).not_eventually_of_forall_not (fun _ hj => hn ((eq _ hj.1.2).mp hj.2))
    (x.law.eventually_and he ht)

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.PersistentObserverPartition

/-!
# Lift a cofinal raw generator trace to a complete observer colour
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
theorem ObserverAtlas.lift_support (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hy : ObservedPeak k S Y n m) (he : ∀ j ∈ Y, (j,n+1) ∈ G ν) :
    ∀ l ∈ H, (l,m+1) ∈ G ν := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have hG := h.observer.system
  obtain ⟨M,hM,hpeak⟩ := hy.2
  intro l hl
  obtain ⟨l',hll'⟩ := exists_gt l
  obtain ⟨i,⟨hi,hiM⟩,hli⟩ := stationary_isCofinal (stationary_inter_isClub hcf h.stationary hM) l'
  obtain ⟨U,hU,ht⟩ := (hpeak i ⟨h.sub hi,hiM⟩).1
  have hg : U.Eventually fun j => (j,n+1) ∈ G ν :=
    U.eventually_mono hU.sites (fun j hj => he j hj.1)
  have hv : (i,m+1) ∈ pcfClosure (rowArray k) (G ν) := by
    have hu' := hU.ultra.pushforward (fun j => (j,n+1))
    exact ⟨_,hu',fun hs => (hu'.small_iff_not_eventually _).mp hs hg,
      (raw_height_iff hk hp hU.ultra (fun _ => n) _).mpr ht⟩
  exact hG.transitive ν (i,m+1) ((hG.closed _).subset hv)
    (h.nested n hn m hm _ hi l hl (hll'.trans_le hli))

end InfinitaryCombinatorics.PCF

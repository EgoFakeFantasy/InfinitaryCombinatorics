import InfinitaryCombinatorics.PCF.ObserverCofinalColumns

/-!
# A uniform last hit for every generator missing an observer terminal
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
/-- The use of uncountable cofinality is at the top of the original
diagram. Countable local cuts are not subsumed. -/
theorem ObserverAtlas.missed_tail (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hi : i ∈ H) (hmiss : (i,0) ∉ G ν) :
    ∃ t a, ∀ n ≥ a, ∀ j ∈ terminalFloor k G E n, t < j → (j,n+1) ∉ G ν := by
  obtain ⟨a,ha⟩ := h.missed_column hd hu hk hp hg hc hw hi hmiss
  have aux (n : ℕ) : ∃ t, a ≤ n → ∀ j ∈ terminalFloor k G E n, t < j → (j,n+1) ∉ G ν := by
    by_cases hn : a ≤ n
    · obtain ⟨t,ht⟩ := BddAbove.of_not_isCofinal (ha n hn)
      exact ⟨t,fun _ j hj htl hmem => htl.not_ge (ht (show j ∈
        {j ∈ terminalFloor k G E n | (j,n+1) ∈ G ν} from ⟨hj,hmem⟩))⟩
    exact ⟨i,fun h' => (hn h').elim⟩
  choose t ht using aux
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have hcl : IsClub (⋂ n, Ici (t n)) := IsClub.iInter hcf hω (fun _ => isClub_Ici _)
  obtain ⟨l,_,hl⟩ := stationary_meets_club h.stationary hcl
  exact ⟨l,a,fun n hn j hj hlj => ht n hn j hj
    ((show t n ≤ l from mem_iInter.mp hl n).trans_lt hlj)⟩

end InfinitaryCombinatorics.PCF

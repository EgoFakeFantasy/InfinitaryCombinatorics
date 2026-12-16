import InfinitaryCombinatorics.PCF.ObserverCoherence

/-!
# Close one club under the actual capturing stations for every input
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
/-- Reduction to an intermediate observer still below the cut. -/
def CapturedInside (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E S H : Set (Point δ))
    (d : ℕ) (t i : Point δ) :=
  ∀ n > d, ∀ j ∈ terminalFloor k G E n, t < j → j < i →
    ∃ m ∈ observedHeights k G E S n, ∃ l ∈ H, l < i ∧
      (j,n+1) ∈ G (finStep (k l) (m+1))

theorem ObserverAtlas.close_captures (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ t M, IsClub M ∧ ∀ i ∈ M, t < i ∧ i ∈ StrictLimitPoints H ∧
      CapturedInside k G E S H d t i := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  obtain ⟨t,ht⟩ := h.capture
  have aux (n : ℕ) (j : Point δ) : ∃ l, d < n → j ∈ terminalFloor k G E n → t < j →
      l ∈ H ∧ ∃ m ∈ observedHeights k G E S n, (j,n+1) ∈ G (finStep (k l) (m+1)) := by
    by_cases he : d < n ∧ j ∈ terminalFloor k G E n ∧ t < j
    · obtain ⟨m,hm,l,hl,_,ha⟩ := ht n he.1 j he.2.1 he.2.2
      exact ⟨l,fun _ _ _ => ⟨hl,m,hm,ha⟩⟩
    exact ⟨t,fun hn hj htl => (he ⟨hn,hj,htl⟩).elim⟩
  choose f hf using aux
  choose L hL hh using fun n => club_closed_below hd hu (f n)
  obtain ⟨u,htu⟩ := exists_gt t
  have hlim := strictLimitPoints_isClub hcf (stationary_isCofinal h.stationary)
  refine ⟨t,_,((isClub_Ici u).inter hcf hlim).inter hcf (IsClub.iInter hcf hω hL),
    fun i hi => ⟨htu.trans_le hi.1.1,hi.1.2,?_⟩⟩
  intro n hn j hj htj hji
  obtain ⟨hl,m,hm,ha⟩ := hf n j hn hj htj
  exact ⟨m,hm,f n j,hl,hh n i (mem_iInter.mp hi.2 n) j hji,ha⟩

end InfinitaryCombinatorics.PCF

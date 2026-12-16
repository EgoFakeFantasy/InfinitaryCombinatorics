import InfinitaryCombinatorics.PCF.ObserverCells

/-!
# Closing every gate on a common club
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
theorem gatesBelow_club (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (H : Set (Point δ)) (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ M : Set (Point δ), IsClub M ∧ ∀ i ∈ M, GatesBelow k G H i := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have aux (n m : ℕ) (j : Point δ) : ∃ l, observerGate k G H n m j →
      l ∈ H ∧ (j,n+1) ∈ G (finStep (k l) (m+1)) := by
    by_cases hg : observerGate k G H n m j
    · obtain ⟨l,hl,_,hmem⟩ := hg
      exact ⟨l,fun _ => ⟨hl,hmem⟩⟩
    exact ⟨j,fun h' => (hg h').elim⟩
  choose f hf using aux
  choose L hL hh using fun n m => club_closed_below hd hu (f n m)
  refine ⟨_,IsClub.iInter hcf hω (fun n => IsClub.iInter hcf hω (hL n)),?_⟩
  intro i hi n m j hji hj
  have hl := hf n m j hj
  exact ⟨_,hl.1,hh n m i (mem_iInter.mp (mem_iInter.mp hi n) m) j hji,hl.2⟩

theorem ObserverAtlas.at_gate (h : ObserverAtlas k μ G E S H d)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hi : i ∈ H) (hg : GatesBelow k G H i)
    (hj : observerGate k G H n m j) (hji : j < i) :
    (j,n+1) ∈ G (finStep (k i) (m+1)) := by
  obtain ⟨l,hl,hli,he⟩ := hg n m j hji hj
  exact h.observer.system.transitive _ (l,m+1) (h.nested n hn m hm i hi l hl hli) he

end InfinitaryCombinatorics.PCF

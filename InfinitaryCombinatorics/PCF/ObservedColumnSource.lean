import InfinitaryCombinatorics.PCF.ObservedColumnCapture

/-!
# All original eligible sites at once, on the unshifted tower branch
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
/-- Unlike the observer set S, the input includes every eligible
point in E, the original domain of the prefix maximum. -/
theorem RecurrentPrefixTower.observed (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (ha : TowerAddresses k b T A id) (hs : S ⊆ A)
    (ho : SelfRowCap k μ G S d) (hn : d < n) :
    ObservedColumn k μ G S (terminalFloor k G E n) d n ∧
      S ⊆ terminalFloor k G E n := by
  have hAE := ha.sub.trans (h.sub.trans hq)
  refine ⟨⟨ho,hn,?_,?_⟩, (ho.plateau.sub_floor (hs.trans hAE)).trans
    (terminalFloor_mono hn.le)⟩
  · intro τ hv ht
    exact hR.rows n τ hv (ht.mono fun _ hj => hR.sub (he hj.1))
  intro i hi j hj hji
  have hval : horizontalRow k 0 i = b i := ha.value i (hs hi)
  have ht := (h.table.active i (h.active (ha.sub (hs hi)))).cover _ hj.1 hji
  rw [hval]
  exact ho.system.transitive _ (j,0) ht (hj.2 n le_rfl)

/-- One observing club for every late row. For each row the finite
palette is fixed before a source or a further observer club is specified. -/
theorem RecurrentPrefixTower.observer_family (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (hA : PcfProject.Stationary A) (ha : TowerAddresses k b T A id) :
    ∃ S ⊆ A, ∃ d L, SelfRowCap k μ G S d ∧ IsClub L ∧
      ∀ n > d, ObservedColumn k μ G S (terminalFloor k G E n) d n ∧
        S ⊆ terminalFloor k G E n ∧ ObservedSchedule k S (terminalFloor k G E n) L n := by
  obtain ⟨S,hs,d,ho⟩ := h.self_cap hd hu hR hq he hA ha
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have aux (n : ℕ) : ∃ L : Set (Point δ), IsClub L ∧
      (d < n → ObservedSchedule k S (terminalFloor k G E n) L n) := by
    by_cases hn : d < n
    · obtain ⟨col,hsub⟩ := h.observed hR hq he ha hs ho hn
      have hx : IsCofinal (terminalFloor k G E n) :=
        stationary_isCofinal (stationary_mono hsub ho.plateau.stationary)
      obtain ⟨L,hL⟩ := col.schedule hd hu hk hp hg hc hx
      exact ⟨L,hL.club,fun _ => hL⟩
    exact ⟨univ,IsClub.univ,fun he => (hn he).elim⟩
  choose L hL hl using aux
  have hi : IsClub (⋂ n, L n) := IsClub.iInter hcf hω hL
  refine ⟨S,hs,d,_,ho,hi,fun n hn => ?_⟩
  obtain ⟨col,hsub⟩ := h.observed hR hq he ha hs ho hn
  exact ⟨col,hsub,(hl n hn).thin (iInter_subset _ n) hi⟩

end InfinitaryCombinatorics.PCF
